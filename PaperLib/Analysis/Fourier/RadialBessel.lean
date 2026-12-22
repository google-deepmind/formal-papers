module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Oscillatory Bessel Asymptotics, Spherical Exponential Integrals, and Radial Fourier Transforms

This module develops two linked pillars of Euclidean radial harmonic analysis in arbitrary
dimension `n ≥ 2`:

1. **Liouville normal form and oscillatory asymptotic of `Real.besselJ`**:
   For every real order `ν`, the Liouville rescaling `u(y) = y ^ (1 / 2) * J_ν(y)` satisfies the
   normal-form differential equation `u''(y) + (1 - (ν ^ 2 - 1 / 4) / y ^ 2) * u(y) = 0` on
   `(0, ∞)`. Analyzing the complex envelope `w(y) = exp (-i y) (u(y) - i u'(y))` via the
   Sonin–Pólya bound `|u(y)| ≤ C₀`, Cauchy convergence with `O(1 / y)` remainder, and analytic
   non-vanishing of `₀F₁(; ν + 1; ·)` establishes the oscillatory asymptotic expansion for all
   `ν > -1`:
   `y ^ (1 / 2) * J_ν(y) = a₁ * exp (i y) + a₂ * exp (-i y) + O(y ^ (-1))` (`y ≥ 1`),
   with `a₁ ≠ 0` and `a₂ = conj a₁`, together with the weighted radial Fourier kernel asymptotic
   for `y ^ (-ν) * J_ν(y)` and its `ν = (n - 2) / 2` (`n ≥ 2`) specialization, plus the exact
   zero-error witness at `ν = 1 / 2`.
2. **`n`-dimensional spherical exponential integrals and Bochner–Hankel radial Fourier transforms**:
   Using the Beta-projected coordinate law of the uniform sphere measure on any finite-dimensional
   real inner product space `E` of dimension `d ≥ 2`, we evaluate the spherical Fourier transform of
   the unit sphere surface measure `volume.toSphere`:
   `∫_{S^{d-1}} exp (±i ⟪x, ω⟫) dσ(ω) = (2π) ^ (d / 2) ‖x‖ ^ (-(d - 2) / 2) J_{(d-2)/2}(‖x‖)`
   for `x ≠ 0`. Combining this with polar-coordinate integration (`HaarToSphere`) yields the
   Bochner–Hankel radial Fourier transform formulas on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) for
   the physics Fourier integrals (`exp (±i ⟪x, ξ⟫)`) as well as Mathlib's `𝓕` and `𝓕⁻`, the
   explicit `n = 3` sine-integral specialization via `J_{1/2}`, and a concrete 3D Gaussian
   radial Fourier evaluation witness.

## Main declarations

* **Liouville normal form and oscillatory Bessel asymptotics** (`namespace Real`):
  `Real.hasDerivAt_rpow_half_mul_besselJ`, `Real.hasDerivAt_deriv_rpow_half_mul_besselJ`,
  `Real.deriv_deriv_rpow_half_mul_besselJ_add`, `Real.exists_besselJ_oscillatory_asymptotic`,
  `Real.exists_rpow_neg_besselJ_oscillatory_asymptotic`,
  `Real.exists_radial_besselJ_oscillatory_asymptotic`,
  `Real.rpow_half_mul_besselJ_one_half_eq_cexp`.
* **Spherical exponential integrals and Bochner–Hankel radial Fourier transforms**
  (`namespace MeasureTheory`):
  `MeasureTheory.integral_toSphere_cos_inner_of_finrank`,
  `MeasureTheory.integral_toSphere_sin_inner_of_finrank`,
  `MeasureTheory.integral_toSphere_cexp_neg_inner_of_finrank`,
  `MeasureTheory.integral_toSphere_cexp_pos_inner_of_finrank`,
  `MeasureTheory.integral_toSphere_cexp_neg_inner`,
  `MeasureTheory.integral_toSphere_cexp_pos_inner`,
  `MeasureTheory.fourierPhys_radial`, `MeasureTheory.fourierPhys_pos_radial`,
  `MeasureTheory.fourier_radial`, `MeasureTheory.fourierInv_radial`,
  `MeasureTheory.fourierPhys_radial_finThree`, `MeasureTheory.fourierPhys_pos_radial_finThree`,
  `MeasureTheory.fourierPhys_gaussian_finThree`,
  `MeasureTheory.integral_Ioi_exp_neg_sq_div_two_mul_sin_mul`.

## References

* Utsav Dewan, *Transference principles for divergence sets of dispersive equations and their
  applications*, arXiv:2610.20480 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Nat Real RealInnerProductSpace FourierTransform

/-! ### Part 1: Liouville Normal Form and Oscillatory Asymptotic of `Real.besselJ` -/

namespace Real

private lemma hasDerivAt_deriv_besselJ_of_pos (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ deriv (besselJ ν) t) (deriv (deriv (besselJ ν)) y) y := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 y] fun t ↦ (besselJ (ν - 1) t - besselJ (ν + 1) t) / 2 := by
    filter_upwards [eventually_gt_nhds hy] with t ht using deriv_besselJ_eq_sub_div ν ht
  have hd : HasDerivAt (fun t ↦ (besselJ (ν - 1) t - besselJ (ν + 1) t) / 2)
      (((besselJ ((ν - 1) - 1) y - besselJ ((ν - 1) + 1) y) / 2 -
        (besselJ ((ν + 1) - 1) y - besselJ ((ν + 1) + 1) y) / 2) / 2) y :=
    ((hasDerivAt_besselJ_div (ν - 1) hy).sub (hasDerivAt_besselJ_div (ν + 1) hy)).div_const 2
  have hd' := hd.congr_of_eventuallyEq hev
  simpa only [hd'.deriv] using hd'

/-- First derivative of the Liouville rescaling `t ↦ t ^ (1 / 2) * J_ν(t)` at `y > 0`. -/
theorem hasDerivAt_rpow_half_mul_besselJ (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) * besselJ ν t)
      (1 / (2 * √y) * besselJ ν y + √y * deriv (besselJ ν) y) y := by
  have hev : (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) * besselJ ν t) =ᶠ[𝓝 y]
      fun t : ℝ ↦ √t * besselJ ν t := by
    filter_upwards [eventually_gt_nhds hy] with t ht
    rw [← sqrt_eq_rpow]
  have hd : HasDerivAt (fun t : ℝ ↦ √t * besselJ ν t)
      (1 / (2 * √y) * besselJ ν y + √y * deriv (besselJ ν) y) y :=
    (hasDerivAt_sqrt hy.ne').mul (hasDerivAt_besselJ ν hy).differentiableAt.hasDerivAt
  exact hd.congr_of_eventuallyEq hev

/-- Second derivative of the Liouville rescaling `t ↦ t ^ (1 / 2) * J_ν(t)` at `y > 0`, expressing
the Liouville normal-form differential equation. -/
theorem hasDerivAt_deriv_rpow_half_mul_besselJ (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) * besselJ ν t))
      (-(1 - (ν ^ 2 - 1 / 4) / y ^ 2) * (y ^ ((1 : ℝ) / 2) * besselJ ν y)) y := by
  have hs : √y ≠ 0 := (sqrt_pos.mpr hy).ne'
  have hev : deriv (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) * besselJ ν t) =ᶠ[𝓝 y]
      fun t : ℝ ↦ 1 / (2 * √t) * besselJ ν t + √t * deriv (besselJ ν) t := by
    filter_upwards [eventually_gt_nhds hy] with t ht
    exact (hasDerivAt_rpow_half_mul_besselJ ν ht).deriv
  have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 / (2 * √t)) (-(1 / (4 * y * √y))) y := by
    refine ((((hasDerivAt_sqrt hy.ne').const_mul 2).inv
      (mul_ne_zero two_ne_zero hs)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ one_div (2 * √t))).congr_deriv ?_
    field_simp [hy.ne', hs]
    rw [sq_sqrt hy.le]
    ring
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ 1 / (2 * √t) * besselJ ν t + √t * deriv (besselJ ν) t)
      (-(1 - (ν ^ 2 - 1 / 4) / y ^ 2) * (y ^ ((1 : ℝ) / 2) * besselJ ν y)) y := by
    refine ((hd_inv.mul (hasDerivAt_besselJ ν hy).differentiableAt.hasDerivAt).add
      ((hasDerivAt_sqrt hy.ne').mul (hasDerivAt_deriv_besselJ_of_pos ν hy))).congr_deriv ?_
    have hode := sq_mul_deriv_deriv_besselJ_add ν hy
    rw [← sqrt_eq_rpow]
    field_simp [hy.ne', hs]
    rw [sq_sqrt hy.le]
    linear_combination 8 * y * hode
  exact hd_rhs.congr_of_eventuallyEq hev

/-- **Liouville normal-form ODE** for `u(y) = y ^ (1 / 2) * J_ν(y)` on `(0, ∞)`:
`u''(y) + (1 - (ν ^ 2 - 1 / 4) / y ^ 2) * u(y) = 0`. -/
theorem deriv_deriv_rpow_half_mul_besselJ_add (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) * besselJ ν t)) y +
      (1 - (ν ^ 2 - 1 / 4) / y ^ 2) * (y ^ ((1 : ℝ) / 2) * besselJ ν y) = 0 := by
  rw [(hasDerivAt_deriv_rpow_half_mul_besselJ ν hy).deriv]
  ring

private def besselLiouville (ν : ℝ) (y : ℝ) : ℝ :=
  y ^ ((1 : ℝ) / 2) * besselJ ν y

private def besselEnvelope (ν : ℝ) (y : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (y : ℂ)) *
    ((besselLiouville ν y : ℂ) - Complex.I * ((deriv (besselLiouville ν) y : ℝ) : ℂ))

private def besselEnvelopeDeriv (ν : ℝ) (y : ℝ) : ℂ :=
  -Complex.I * Complex.exp (-Complex.I * (y : ℂ)) *
    ((((ν ^ 2 - 1 / 4) / y ^ 2 * besselLiouville ν y : ℝ) : ℂ))

private lemma hasDerivAt_besselEnvelope (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (besselEnvelope ν) (besselEnvelopeDeriv ν y) y := by
  have hu : HasDerivAt (besselLiouville ν) (deriv (besselLiouville ν) y) y :=
    (hasDerivAt_rpow_half_mul_besselJ ν hy).differentiableAt.hasDerivAt
  have hu' : HasDerivAt (deriv (besselLiouville ν))
      (-(1 - (ν ^ 2 - 1 / 4) / y ^ 2) * besselLiouville ν y) y :=
    hasDerivAt_deriv_rpow_half_mul_besselJ ν hy
  have hu_c : HasDerivAt (fun t : ℝ ↦ (besselLiouville ν t : ℂ))
      ((deriv (besselLiouville ν) y : ℝ) : ℂ) y :=
    hu.ofReal_comp
  have hu'_c : HasDerivAt (fun t : ℝ ↦ ((deriv (besselLiouville ν) t : ℝ) : ℂ))
      (((-(1 - (ν ^ 2 - 1 / 4) / y ^ 2) * besselLiouville ν y : ℝ)) : ℂ) y :=
    hu'.ofReal_comp
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)))
      (Complex.exp (-Complex.I * (y : ℂ)) * (-Complex.I)) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (t : ℂ)) (-Complex.I) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-Complex.I)
    exact hlin.cexp
  have hfac : HasDerivAt
      (fun t : ℝ ↦ (besselLiouville ν t : ℂ) - Complex.I * ((deriv (besselLiouville ν) t : ℝ) : ℂ))
      (((deriv (besselLiouville ν) y : ℝ) : ℂ) -
        Complex.I * (((-(1 - (ν ^ 2 - 1 / 4) / y ^ 2) * besselLiouville ν y : ℝ)) : ℂ)) y :=
    hu_c.sub (hu'_c.const_mul Complex.I)
  refine (hexp.mul hfac).congr_deriv ?_
  dsimp only [besselEnvelopeDeriv]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    Complex.exp (-Complex.I * (y : ℂ)) * ((deriv (besselLiouville ν) y : ℝ) : ℂ) * hI2

private lemma continuousOn_besselEnvelopeDeriv (ν : ℝ) :
    ContinuousOn (besselEnvelopeDeriv ν) (Ioi 0) := by
  have hu_cont : ContinuousOn (besselLiouville ν) (Ioi 0) :=
    fun y hy ↦ (hasDerivAt_rpow_half_mul_besselJ ν hy).continuousAt.continuousWithinAt
  have hfrac : ContinuousOn (fun y : ℝ ↦ (ν ^ 2 - 1 / 4) / y ^ 2 * besselLiouville ν y) (Ioi 0) :=
    (continuousOn_const.div (by fun_prop) fun y hy ↦ pow_ne_zero 2 (mem_Ioi.mp hy).ne').mul hu_cont
  have hexp : ContinuousOn (fun y : ℝ ↦ -Complex.I * Complex.exp (-Complex.I * (y : ℂ))) (Ioi 0) :=
    (by fun_prop : Continuous fun y : ℝ ↦
      -Complex.I * Complex.exp (-Complex.I * (y : ℂ))).continuousOn
  exact hexp.mul (Complex.continuous_ofReal.comp_continuousOn hfrac)

private lemma norm_besselEnvelopeDeriv (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖besselEnvelopeDeriv ν y‖ = |ν ^ 2 - 1 / 4| / y ^ 2 * |besselLiouville ν y| := by
  dsimp only [besselEnvelopeDeriv]
  have hexp : ‖Complex.exp (-Complex.I * (y : ℂ))‖ = 1 := by
    rw [show -Complex.I * (y : ℂ) = ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, hexp, one_mul, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hy)]

private lemma besselLiouville_eq_re_cexp_mul_envelope (ν y : ℝ) :
    besselLiouville ν y = (Complex.exp (Complex.I * (y : ℂ)) * besselEnvelope ν y).re := by
  dsimp only [besselEnvelope]
  rw [← mul_assoc, ← Complex.exp_add, show Complex.I * (y : ℂ) + -Complex.I * (y : ℂ) = 0 by ring,
    Complex.exp_zero, one_mul]
  simp

private lemma abs_besselLiouville_le_norm_besselEnvelope (ν y : ℝ) :
    |besselLiouville ν y| ≤ ‖besselEnvelope ν y‖ := by
  rw [besselLiouville_eq_re_cexp_mul_envelope]
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, show Complex.I * (y : ℂ) = (y : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_besselEnvelope_sub_le (ν : ℝ) {B a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, |besselLiouville ν t| ≤ B) :
    ‖besselEnvelope ν b - besselEnvelope ν a‖ ≤ |ν ^ 2 - 1 / 4| * B * (a⁻¹ - b⁻¹) := by
  have hzero_not_mem : (0 : ℝ) ∉ uIcc a b := fun h0 ↦
    not_lt.mpr (uIcc_of_le hab ▸ h0).1 ha
  have hint_deriv : IntervalIntegrable (besselEnvelopeDeriv ν) volume a b :=
    ((continuousOn_besselEnvelopeDeriv ν).mono fun t ht ↦
      ha.trans_le (uIcc_of_le hab ▸ ht).1).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_besselEnvelope ν (ha.trans_le (uIcc_of_le hab ▸ ht).1)) hint_deriv
  rw [← hftc]
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ |ν ^ 2 - 1 / 4| * B * t ^ (-2 : ℤ)) volume a b :=
    (intervalIntegral.intervalIntegrable_zpow (n := -2) (Or.inr hzero_not_mem)).const_mul _
  have hmono : ∫ t in a..b, ‖besselEnvelopeDeriv ν t‖ ≤
      ∫ t in a..b, |ν ^ 2 - 1 / 4| * B * t ^ (-2 : ℤ) := by
    refine intervalIntegral.integral_mono_on hab hint_deriv.norm hinv_int fun t ht ↦ ?_
    have ht0 : 0 < t := ha.trans_le ht.1
    rw [norm_besselEnvelopeDeriv ν ht0, zpow_neg, zpow_two, ← sq, ← div_eq_mul_inv, mul_div_assoc]
    calc |ν ^ 2 - 1 / 4| / t ^ 2 * |besselLiouville ν t|
        ≤ |ν ^ 2 - 1 / 4| / t ^ 2 * B := by gcongr; exact hu t ht
      _ = |ν ^ 2 - 1 / 4| * (B / t ^ 2) := by ring
  have heval : ∫ t in a..b, |ν ^ 2 - 1 / 4| * B * t ^ (-2 : ℤ) =
      |ν ^ 2 - 1 / 4| * B * (a⁻¹ - b⁻¹) := by
    rw [intervalIntegral.integral_const_mul,
      integral_zpow (n := -2) (Or.inr ⟨by norm_num, hzero_not_mem⟩)]
    simp only [Int.reduceAdd, Int.reduceNeg, zpow_neg_one, Int.cast_neg]
    ring
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans (hmono.trans heval.le)

private lemma exists_tendsto_besselEnvelope (ν : ℝ) :
    ∃ w_inf : ℂ, ∃ M : ℝ, 0 ≤ M ∧
      Tendsto (besselEnvelope ν) atTop (𝓝 w_inf) ∧
      ∀ y : ℝ, 1 ≤ y → ‖besselEnvelope ν y - w_inf‖ ≤ M / y := by
  obtain ⟨C₀, hC₀, hJ⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all ν
  have hu_bdd : ∀ t : ℝ, 1 ≤ t → |besselLiouville ν t| ≤ C₀ := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    dsimp only [besselLiouville]
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos ht0 _)]
    calc t ^ ((1 : ℝ) / 2) * |besselJ ν t|
        ≤ t ^ ((1 : ℝ) / 2) * (C₀ * t ^ (-(1 / 2 : ℝ))) := by gcongr; exact hJ t ht
      _ = C₀ * (t ^ ((1 : ℝ) / 2) * t ^ (-((1 : ℝ) / 2))) := by ring
      _ = C₀ := by rw [← rpow_add ht0, add_neg_cancel, rpow_zero, mul_one]
  let M : ℝ := |ν ^ 2 - 1 / 4| * C₀
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) hC₀.le
  have hdiff : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b →
      ‖besselEnvelope ν b - besselEnvelope ν a‖ ≤ M / a := fun {a b} ha hab ↦ by
    have ha0 : 0 < a := zero_lt_one.trans_le ha
    have hb0 : 0 < b := ha0.trans_le hab
    have h := norm_besselEnvelope_sub_le ν ha0 hab
      fun t ht ↦ hu_bdd t (ha.trans ht.1)
    calc ‖besselEnvelope ν b - besselEnvelope ν a‖
        ≤ M * (a⁻¹ - b⁻¹) := h
      _ ≤ M * a⁻¹ := by
          gcongr
          linarith [inv_pos.mpr hb0]
      _ = M / a := by rw [div_eq_mul_inv]
  have hcauchy : Cauchy (Filter.map (besselEnvelope ν) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨atTop_neBot.map _, fun ε hε ↦ ?_⟩
    let N : ℝ := max 1 (M / ε + 1)
    have hN_pos : 0 < N := lt_max_of_lt_left zero_lt_one
    have hN : M / N < ε := by
      rw [div_lt_iff₀ hN_pos]
      have h1 : M / ε + 1 ≤ N := le_max_right _ _
      have h2 : M = ε * (M / ε) := by field_simp [hε.ne']
      nlinarith
    refine ⟨besselEnvelope ν '' Ici N,
      Filter.image_mem_map (Ici_mem_atTop N), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [dist_eq_norm]
    rcases le_total s t with hst | hts
    · rw [norm_sub_rev]
      calc ‖besselEnvelope ν t - besselEnvelope ν s‖
          ≤ M / s := hdiff ((le_max_left _ _).trans hs) hst
        _ ≤ M / N := by gcongr; exact hs
        _ < ε := hN
    · calc ‖besselEnvelope ν s - besselEnvelope ν t‖
          ≤ M / t := hdiff ((le_max_left _ _).trans ht) hts
        _ ≤ M / N := by gcongr; exact ht
        _ < ε := hN
  obtain ⟨w_inf, hw⟩ := CompleteSpace.complete hcauchy
  have hw : Tendsto (besselEnvelope ν) atTop (𝓝 w_inf) := hw
  refine ⟨w_inf, M, hM, hw, fun y hy ↦ ?_⟩
  have hlim : Tendsto (fun T : ℝ ↦ ‖besselEnvelope ν T - besselEnvelope ν y‖) atTop
      (𝓝 ‖w_inf - besselEnvelope ν y‖) :=
    (hw.sub tendsto_const_nhds).norm
  have hle : ‖w_inf - besselEnvelope ν y‖ ≤ M / y :=
    le_of_tendsto hlim (eventually_atTop.mpr ⟨y, fun T hT ↦ hdiff hy hT⟩)
  rwa [norm_sub_rev] at hle

private lemma besselEnvelope_limit_ne_zero {ν : ℝ} (hν : -1 < ν) {w_inf : ℂ} {M : ℝ}
    (hw : Tendsto (besselEnvelope ν) atTop (𝓝 w_inf))
    (hbd : ∀ y : ℝ, 1 ≤ y → ‖besselEnvelope ν y - w_inf‖ ≤ M / y) :
    w_inf ≠ 0 := by
  intro hw0
  subst hw0
  have hM : 0 ≤ M := by
    have h1 := hbd 1 le_rfl
    rw [sub_zero, div_one] at h1
    exact (norm_nonneg _).trans h1
  have hbdd1 : ∀ y : ℝ, 1 ≤ y → ‖besselEnvelope ν y‖ ≤ M := fun y hy ↦ by
    have h := hbd y hy
    rw [sub_zero] at h
    exact h.trans (div_le_self hM hy)
  let Y : ℝ := max 1 (2 * |ν ^ 2 - 1 / 4|)
  have hY1 : 1 ≤ Y := le_max_left _ _
  have hY_pos : 0 < Y := zero_lt_one.trans_le hY1
  have hiter : ∀ k : ℕ, ∀ y : ℝ, Y ≤ y → ‖besselEnvelope ν y‖ ≤ (1 / 2 : ℝ) ^ k * M := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simpa using hbdd1 y (hY1.trans hy)
    | succ k ih =>
      intro y hy
      have hy0 : 0 < y := hY_pos.trans_le hy
      have hT : ∀ T : ℝ, y ≤ T →
          ‖besselEnvelope ν T - besselEnvelope ν y‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * M := fun T hT ↦ by
        have hstep := norm_besselEnvelope_sub_le ν hy0 hT fun t ht ↦
          (abs_besselLiouville_le_norm_besselEnvelope ν t).trans (ih t (hy.trans ht.1))
        have hT0 : 0 < T := hy0.trans_le hT
        have hratio : |ν ^ 2 - 1 / 4| / y ≤ 1 / 2 := by
          rw [div_le_iff₀ hy0]
          have h2a : 2 * |ν ^ 2 - 1 / 4| ≤ y := (le_max_right _ _).trans hy
          linarith
        calc ‖besselEnvelope ν T - besselEnvelope ν y‖
            ≤ |ν ^ 2 - 1 / 4| * ((1 / 2 : ℝ) ^ k * M) * (y⁻¹ - T⁻¹) := hstep
          _ ≤ |ν ^ 2 - 1 / 4| * ((1 / 2 : ℝ) ^ k * M) * y⁻¹ := by
              gcongr
              linarith [inv_pos.mpr hT0]
          _ = (|ν ^ 2 - 1 / 4| / y) * ((1 / 2 : ℝ) ^ k * M) := by ring
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * M) := by gcongr
          _ = (1 / 2 : ℝ) ^ (k + 1) * M := by rw [pow_succ']; ring
      have hlim : Tendsto (fun T : ℝ ↦ ‖besselEnvelope ν T - besselEnvelope ν y‖) atTop
          (𝓝 ‖(0 : ℂ) - besselEnvelope ν y‖) := (hw.sub tendsto_const_nhds).norm
      simpa only [zero_sub, norm_neg] using
        le_of_tendsto hlim (eventually_atTop.mpr ⟨y, hT⟩)
  have hzero_env : ∀ y : ℝ, Y ≤ y → besselEnvelope ν y = 0 := fun y hy ↦ by
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * M) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const M
    have hle : ‖besselEnvelope ν y‖ ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k y hy)
    exact norm_le_zero_iff.mp hle
  have hzero_J : ∀ y : ℝ, Y ≤ y → besselJ ν y = 0 := fun y hy ↦ by
    have hy0 : 0 < y := hY_pos.trans_le hy
    have hu0 : besselLiouville ν y = 0 := by
      rw [besselLiouville_eq_re_cexp_mul_envelope, hzero_env y hy, mul_zero, Complex.zero_re]
    exact (mul_eq_zero.mp hu0).resolve_left (rpow_pos_of_pos hy0 _).ne'
  -- Transfer vanishing on `[Y, ∞)` to the entire function `₀F₁(; ν + 1; ·)` on `ℂ`.
  let F : ℂ → ℂ := Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)}
  have hF_an : AnalyticOnNhd ℂ F Set.univ := Complex.analyticOnNhd_regularizedHGFun_zero
  let z₀ : ℂ := ((-((Y + 1) / 2) ^ 2 : ℝ) : ℂ)
  have hF_zero_ray : ∀ y : ℝ, Y ≤ y → F ((-((y / 2) ^ 2) : ℝ) : ℂ) = 0 := fun y hy ↦ by
    have hy0 : 0 < y := hY_pos.trans_le hy
    have hre : (F ((-((y / 2) ^ 2) : ℝ) : ℂ)).re = 0 := by
      have hJ0 := hzero_J y hy
      rw [besselJ_eq_rpow_mul] at hJ0
      exact (mul_eq_zero.mp hJ0).resolve_left (rpow_pos_of_pos (half_pos hy0) _).ne'
    have him : (F ((-((y / 2) ^ 2) : ℝ) : ℂ)).im = 0 :=
      Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 1) (-((y / 2) ^ 2))
    exact Complex.ext (by simpa using hre) (by simpa using him)
  let seq : ℕ → ℂ := fun k ↦ ((-(((Y + 1 + ((k : ℝ) + 1)⁻¹) / 2) ^ 2) : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝 z₀) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ one_div ((k : ℝ) + 1)
    have h1 : Tendsto (fun k : ℕ ↦ Y + 1 + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (Y + 1)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv
    have h2 : Tendsto (fun k : ℕ ↦ -(((Y + 1 + ((k : ℝ) + 1)⁻¹) / 2) ^ 2)) atTop
        (𝓝 (-(((Y + 1) / 2) ^ 2))) :=
      ((h1.div_const 2).pow 2).neg
    exact (Complex.continuous_ofReal.tendsto _).comp h2
  have hseq_ne : ∀ k : ℕ, seq k ≠ z₀ := fun k heq ↦ by
    have hreal : -(((Y + 1 + ((k : ℝ) + 1)⁻¹) / 2) ^ 2) = -(((Y + 1) / 2) ^ 2) :=
      Complex.ofReal_injective heq
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    nlinarith
  have hseq_within : Tendsto seq atTop (𝓝[≠] z₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
      (Eventually.of_forall fun k ↦ hseq_ne k)
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, F z = 0 := by
    refine hseq_within.frequently (Frequently.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    exact hF_zero_ray (Y + 1 + ((k : ℝ) + 1)⁻¹) (by linarith)
  have hF0 : F 0 = 0 :=
    hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z₀) hfreq
      (mem_univ 0)
  have hre0 : (F 0).re = (Gamma (ν + 1))⁻¹ :=
    Complex.regularizedHGFun_zero_singleton_ofReal_zero_re (ν + 1)
  have hpos : 0 < (Gamma (ν + 1))⁻¹ := inv_pos.mpr (Gamma_pos_of_pos (by linarith))
  rw [hF0, Complex.zero_re] at hre0
  linarith

/-- **Bessel oscillatory asymptotic theorem**: for every real order `ν > -1`, there exist nonzero
complex conjugate amplitudes `a₁, a₂ : ℂ` (`a₁ ≠ 0`, `a₂ = conj a₁`) and a constant `C > 0` such
that for all `y ≥ 1`,
`‖y ^ (1 / 2) * J_ν(y) - (a₁ * exp (i y) + a₂ * exp (-i y))‖ ≤ C * y ^ (-1)`. -/
theorem exists_besselJ_oscillatory_asymptotic {ν : ℝ} (hν : -1 < ν) :
    ∃ (a₁ a₂ : ℂ) (C : ℝ), a₁ ≠ 0 ∧ a₂ = starRingEnd ℂ a₁ ∧ 0 < C ∧
      ∀ y : ℝ, 1 ≤ y →
        ‖((y ^ ((1 : ℝ) / 2) * besselJ ν y : ℝ) : ℂ) -
          (a₁ * Complex.exp (Complex.I * y) + a₂ * Complex.exp (-Complex.I * y))‖ ≤
          C * y ^ (-1 : ℝ) := by
  obtain ⟨w_inf, M, hM, hw, hbd⟩ := exists_tendsto_besselEnvelope ν
  have hw_ne : w_inf ≠ 0 := besselEnvelope_limit_ne_zero hν hw hbd
  refine ⟨w_inf / 2, starRingEnd ℂ (w_inf / 2), M + 1,
    div_ne_zero hw_ne two_ne_zero, rfl, by linarith, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hre_id : ((besselLiouville ν y : ℝ) : ℂ) -
      ((w_inf / 2) * Complex.exp (Complex.I * y) +
        starRingEnd ℂ (w_inf / 2) * Complex.exp (-Complex.I * y)) =
      (((Complex.exp (Complex.I * y) * (besselEnvelope ν y - w_inf)).re : ℝ) : ℂ) := by
    have hconj_exp : starRingEnd ℂ (Complex.exp (Complex.I * (y : ℂ))) =
        Complex.exp (-Complex.I * (y : ℂ)) := by
      rw [← Complex.exp_conj]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hre_u : ((besselLiouville ν y : ℝ) : ℂ) =
        (Complex.exp (Complex.I * y) * besselEnvelope ν y +
          starRingEnd ℂ (Complex.exp (Complex.I * y) * besselEnvelope ν y)) / 2 := by
      rw [besselLiouville_eq_re_cexp_mul_envelope, Complex.add_conj]
      push_cast
      ring
    have hre_err : (((Complex.exp (Complex.I * y) * (besselEnvelope ν y - w_inf)).re : ℝ) : ℂ) =
        (Complex.exp (Complex.I * y) * (besselEnvelope ν y - w_inf) +
          starRingEnd ℂ (Complex.exp (Complex.I * y) * (besselEnvelope ν y - w_inf))) / 2 := by
      rw [Complex.add_conj]
      push_cast
      ring
    rw [hre_u, hre_err]
    simp only [map_mul, map_sub, map_div₀, map_ofNat, hconj_exp]
    ring
  change ‖((besselLiouville ν y : ℝ) : ℂ) -
      ((w_inf / 2) * Complex.exp (Complex.I * y) +
        starRingEnd ℂ (w_inf / 2) * Complex.exp (-Complex.I * y))‖ ≤ (M + 1) * y ^ (-1 : ℝ)
  rw [hre_id, Complex.norm_real, Real.norm_eq_abs]
  have hexp_norm : ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := by
    rw [show Complex.I * (y : ℂ) = (y : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  calc |(Complex.exp (Complex.I * y) * (besselEnvelope ν y - w_inf)).re|
      ≤ ‖Complex.exp (Complex.I * y) * (besselEnvelope ν y - w_inf)‖ := Complex.abs_re_le_norm _
    _ = ‖besselEnvelope ν y - w_inf‖ := by rw [norm_mul, hexp_norm, one_mul]
    _ ≤ M / y := hbd y hy
    _ ≤ (M + 1) / y := by gcongr; linarith
    _ = (M + 1) * y ^ (-1 : ℝ) := by rw [rpow_neg_one, div_eq_mul_inv]

/-- **Weighted Bessel oscillatory asymptotic**: for every `ν > -1`, there exist `a₁, a₂ : ℂ`
(`a₁ ≠ 0`, `a₂ = conj a₁`) and `C > 0` such that for all `y ≥ 1`,
`‖y ^ (-ν) * J_ν(y) - y ^ (-ν - 1 / 2) * (a₁ * exp (i y) + a₂ * exp (-i y))‖`
is at most `C * y ^ (-ν - 3 / 2)`. -/
theorem exists_rpow_neg_besselJ_oscillatory_asymptotic {ν : ℝ} (hν : -1 < ν) :
    ∃ (a₁ a₂ : ℂ) (C : ℝ), a₁ ≠ 0 ∧ a₂ = starRingEnd ℂ a₁ ∧ 0 < C ∧
      ∀ y : ℝ, 1 ≤ y →
        ‖((y ^ (-ν) * besselJ ν y : ℝ) : ℂ) -
          ((y ^ (-ν - 1 / 2) : ℝ) : ℂ) *
            (a₁ * Complex.exp (Complex.I * y) + a₂ * Complex.exp (-Complex.I * y))‖ ≤
          C * y ^ (-ν - 3 / 2) := by
  obtain ⟨a₁, a₂, C, ha₁, ha₂, hC, hbd⟩ := exists_besselJ_oscillatory_asymptotic hν
  refine ⟨a₁, a₂, C, ha₁, ha₂, hC, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hpow1 : y ^ (-ν) = y ^ (-ν - 1 / 2) * y ^ ((1 : ℝ) / 2) := by
    rw [← rpow_add hy0]
    congr 1
    ring
  have hpow2 : y ^ (-ν - 1 / 2) * y ^ (-1 : ℝ) = y ^ (-ν - 3 / 2) := by
    rw [← rpow_add hy0]
    congr 1
    ring
  have hfac : ((y ^ (-ν) * besselJ ν y : ℝ) : ℂ) -
      ((y ^ (-ν - 1 / 2) : ℝ) : ℂ) *
        (a₁ * Complex.exp (Complex.I * y) + a₂ * Complex.exp (-Complex.I * y)) =
      ((y ^ (-ν - 1 / 2) : ℝ) : ℂ) *
        (((y ^ ((1 : ℝ) / 2) * besselJ ν y : ℝ) : ℂ) -
          (a₁ * Complex.exp (Complex.I * y) + a₂ * Complex.exp (-Complex.I * y))) := by
    rw [hpow1, mul_assoc, Complex.ofReal_mul, mul_sub]
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_nonneg hy0.le _)]
  calc y ^ (-ν - 1 / 2) *
        ‖((y ^ ((1 : ℝ) / 2) * besselJ ν y : ℝ) : ℂ) -
          (a₁ * Complex.exp (Complex.I * y) + a₂ * Complex.exp (-Complex.I * y))‖
      ≤ y ^ (-ν - 1 / 2) * (C * y ^ (-1 : ℝ)) := by gcongr; exact hbd y hy
    _ = C * (y ^ (-ν - 1 / 2) * y ^ (-1 : ℝ)) := by ring
    _ = C * y ^ (-ν - 3 / 2) := by rw [hpow2]

/-- **Radial Fourier kernel oscillatory asymptotic** in dimension `n ≥ 2`: for `ν = (n - 2) / 2`,
there exist `a₁, a₂ : ℂ` (`a₁ ≠ 0`, `a₂ = conj a₁`) and `C > 0` such that for all `y ≥ 1`,
`‖y ^ (-(n - 2) / 2) * J_{(n - 2)/2}(y) - y ^ (-(n - 1) / 2) * (a₁ * exp (i y) + a₂ * exp (-i y))‖`
is at most `C * y ^ (-(n + 1) / 2)`. -/
theorem exists_radial_besselJ_oscillatory_asymptotic {n : ℕ} (hn : 2 ≤ n) :
    ∃ (a₁ a₂ : ℂ) (C : ℝ), a₁ ≠ 0 ∧ a₂ = starRingEnd ℂ a₁ ∧ 0 < C ∧
      ∀ y : ℝ, 1 ≤ y →
        ‖((y ^ (-(((n : ℝ) - 2) / 2)) * besselJ (((n : ℝ) - 2) / 2) y : ℝ) : ℂ) -
          ((y ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ) *
            (a₁ * Complex.exp (Complex.I * y) + a₂ * Complex.exp (-Complex.I * y))‖ ≤
          C * y ^ (-(((n : ℝ) + 1) / 2)) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hν : (-1 : ℝ) < ((n : ℝ) - 2) / 2 := by linarith
  obtain ⟨a₁, a₂, C, ha₁, ha₂, hC, hbd⟩ := exists_rpow_neg_besselJ_oscillatory_asymptotic hν
  refine ⟨a₁, a₂, C, ha₁, ha₂, hC, fun y hy ↦ ?_⟩
  have he1 : -(((n : ℝ) - 2) / 2) - 1 / 2 = -(((n : ℝ) - 1) / 2) := by ring
  have he2 : -(((n : ℝ) - 2) / 2) - 3 / 2 = -(((n : ℝ) + 1) / 2) := by ring
  simpa only [he1, he2] using hbd y hy

/-- Exact oscillatory witness at `ν = 1 / 2`: for all `0 < y`,
`y ^ (1 / 2) * J_{1/2}(y) = (-i / √(2π)) * exp (i y) + (i / √(2π)) * exp (-i y)`
with zero asymptotic error and nonzero conjugate amplitudes `a₁ = -i / √(2π)`, `a₂ = conj a₁`. -/
theorem rpow_half_mul_besselJ_one_half_eq_cexp {y : ℝ} (hy : 0 < y) :
    ((y ^ ((1 : ℝ) / 2) * besselJ (1 / 2) y : ℝ) : ℂ) =
      (-Complex.I / (√(2 * π) : ℂ)) * Complex.exp (Complex.I * y) +
        (Complex.I / (√(2 * π) : ℂ)) * Complex.exp (-Complex.I * y) := by
  have hJ : y ^ ((1 : ℝ) / 2) * besselJ (1 / 2) y = √(2 / π) * sin y := by
    rw [besselJ_one_half hy, ← sqrt_eq_rpow, ← mul_assoc, ← sqrt_mul hy.le]
    congr 2
    field_simp [hy.ne', pi_ne_zero]
  have hsqrt : (√(2 / π) : ℂ) = 2 / (√(2 * π) : ℂ) := by
    have hreal : √(2 / π) = 2 / √(2 * π) := by
      have hs : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
      rw [eq_div_iff hs.ne', ← sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / π),
        show 2 / π * (2 * π) = 2 ^ 2 by field_simp [pi_ne_zero], sqrt_sq zero_le_two]
    exact_mod_cast hreal
  have hsin : (sin y : ℂ) =
      (Complex.exp (-Complex.I * (y : ℂ)) - Complex.exp (Complex.I * (y : ℂ))) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin, show (y : ℂ) * Complex.I = Complex.I * (y : ℂ) by ring,
      show -(y : ℂ) * Complex.I = -Complex.I * (y : ℂ) by ring]
  have hs_ne : (√(2 * π) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (by positivity)).ne'
  rw [hJ, Complex.ofReal_mul, hsqrt, hsin]
  field_simp [hs_ne]
  ring

end Real

/-! ### Part 2: Spherical Exponential Integrals and Bochner–Hankel Radial Fourier Transforms -/

namespace MeasureTheory

section SphericalBessel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_inner_pow_div_uniformSphereMeasure_signed (hd : 2 ≤ Module.finrank ℝ E)
    {x : E} (hx : x ≠ 0) (j : ℕ) :
    ∫ ω : sphere (0 : E) 1,
        (-1 : ℝ) ^ j * ⟪x, (ω : E)⟫ ^ (2 * j) / (2 * j)!
        ∂TauCeti.Probability.uniformSphereMeasure E =
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) *
        (‖x‖ / 2) ^ (1 - (Module.finrank ℝ E : ℝ) / 2) *
        ((-1 : ℝ) ^ j * (‖x‖ / 2) ^ (2 * (j : ℝ) + ((Module.finrank ℝ E : ℝ) / 2 - 1)) /
          (j ! * Real.Gamma (j + ((Module.finrank ℝ E : ℝ) / 2 - 1) + 1))) := by
  set b : ℝ := (Module.finrank ℝ E : ℝ) / 2 with hb_def
  have hκ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have ha : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by linarith
  have hb : 0 < b := by linarith
  have hmoment : ∫ ω : sphere (0 : E) 1, ⟪x, (ω : E)⟫ ^ (2 * j)
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ‖x‖ ^ (2 * j) *
        (Real.Gamma (1 / 2 + j) * Real.Gamma b / (Real.Gamma (1 / 2) * Real.Gamma (b + j))) := by
    simp_rw [pow_mul]
    rw [← integral_map (f := fun y : ℝ ↦ y ^ j) (by fun_prop) (by fun_prop),
      TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd x,
      integral_map (by fun_prop) (by fun_prop)]
    have hab : (1 / 2 : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) / 2 = b := by rw [hb_def]; ring
    simp_rw [mul_pow]
    rw [integral_const_mul, TauCeti.Probability.integral_pow_betaMeasure (by norm_num) ha, hab]
  have hA : 0 < (‖x‖ / 2) ^ (1 - b) := Real.rpow_pos_of_pos (by positivity) _
  have hexp : (‖x‖ / 2) ^ (2 * (j : ℝ) + (b - 1)) =
      ‖x‖ ^ (2 * j) / 4 ^ j / (‖x‖ / 2) ^ (1 - b) := by
    have hsum : 2 * (j : ℝ) + (b - 1) + (1 - b) = ((2 * j : ℕ) : ℝ) := by push_cast; ring
    have hfour : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [eq_div_iff hA.ne', ← Real.rpow_add (by positivity), hsum, Real.rpow_natCast, div_pow,
      pow_mul 2, hfour]
  have hGb : 0 < Real.Gamma (b + j) := Real.Gamma_pos_of_pos (by positivity)
  have hidx : (j : ℝ) + (b - 1) + 1 = b + j := by ring
  have hrew : (fun ω : sphere (0 : E) 1 ↦ (-1 : ℝ) ^ j * ⟪x, (ω : E)⟫ ^ (2 * j) / (2 * j)!) =
      fun ω : sphere (0 : E) 1 ↦ ((-1 : ℝ) ^ j / (2 * j)!) * ⟪x, (ω : E)⟫ ^ (2 * j) := by
    ext ω; ring
  rw [hrew, integral_const_mul, hmoment, add_comm (1 / 2 : ℝ),
    Real.Gamma_nat_add_half_eq_factorial, Real.Gamma_one_half_eq, hexp, hidx]
  field_simp

private lemma integral_cos_inner_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E) {x : E}
    (hx : x ≠ 0) :
    ∫ ω : sphere (0 : E) 1, Real.cos ⟪x, (ω : E)⟫ ∂TauCeti.Probability.uniformSphereMeasure E =
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) *
        (‖x‖ / 2) ^ (1 - (Module.finrank ℝ E : ℝ) / 2) *
        Real.besselJ ((Module.finrank ℝ E : ℝ) / 2 - 1) ‖x‖ := by
  have : Nontrivial E := ⟨⟨x, 0, hx⟩⟩
  set F : ℕ → sphere (0 : E) 1 → ℝ :=
    fun j ω ↦ (-1 : ℝ) ^ j * ⟪x, (ω : E)⟫ ^ (2 * j) / (2 * j)! with hF
  have hnorm_le (j : ℕ) (ω : sphere (0 : E) 1) : ‖F j ω‖ ≤ ‖x‖ ^ (2 * j) / (2 * j)! := by
    have hx_le : |⟪x, (ω : E)⟫| ≤ ‖x‖ := by
      simpa [norm_eq_of_mem_sphere ω] using abs_real_inner_le_norm x (ω : E)
    simp only [hF, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast]
    gcongr
  have hF_int (j : ℕ) : Integrable (F j) (TauCeti.Probability.uniformSphereMeasure E) :=
    Integrable.of_bound (by fun_prop) (‖x‖ ^ (2 * j) / (2 * j)!)
      (Eventually.of_forall (hnorm_le j))
  have hdom : Summable fun j : ℕ ↦
      ∫ ω : sphere (0 : E) 1, ‖F j ω‖ ∂TauCeti.Probability.uniformSphereMeasure E := by
    have hsum_top : Summable fun j : ℕ ↦ ‖x‖ ^ (2 * j) / (2 * j)! :=
      (Real.summable_pow_div_factorial ‖x‖).comp_injective (mul_right_injective₀ two_ne_zero)
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) hsum_top
    calc ∫ ω : sphere (0 : E) 1, ‖F j ω‖ ∂TauCeti.Probability.uniformSphereMeasure E
        ≤ ∫ _ : sphere (0 : E) 1, (‖x‖ ^ (2 * j) / (2 * j)!)
            ∂TauCeti.Probability.uniformSphereMeasure E :=
          integral_mono (hF_int j).norm (integrable_const _) (hnorm_le j)
      _ = ‖x‖ ^ (2 * j) / (2 * j)! := by simp
  have hsum := hasSum_integral_of_summable_integral_norm hF_int hdom
  have htsum : (fun ω : sphere (0 : E) 1 ↦ ∑' j : ℕ, F j ω) =
      fun ω : sphere (0 : E) 1 ↦ Real.cos ⟪x, (ω : E)⟫ := by
    ext ω
    exact (Real.hasSum_cos ⟪x, (ω : E)⟫).tsum_eq
  rw [htsum] at hsum
  have hseries := (Real.hasSum_besselJ ((Module.finrank ℝ E : ℝ) / 2 - 1) ‖x‖).mul_left
    (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) * (‖x‖ / 2) ^ (1 - (Module.finrank ℝ E : ℝ) / 2))
  simp_rw [hF, integral_inner_pow_div_uniformSphereMeasure_signed hd hx] at hsum
  exact hsum.unique hseries

/-- **Spherical cosine integral in dimension `d ≥ 2`**: on any finite-dimensional real inner
product space `E` of dimension `d ≥ 2` and any nonzero `x : E`,
`∫_{S^{d-1}} cos ⟪x, ω⟫ dσ(ω) = (2π) ^ (d / 2) * ‖x‖ ^ (-(d - 2) / 2) * J_{(d - 2) / 2}(‖x‖)`. -/
theorem integral_toSphere_cos_inner_of_finrank (hd : 2 ≤ Module.finrank ℝ E) {x : E} (hx : x ≠ 0) :
    ∫ ω : sphere (0 : E) 1, Real.cos ⟪x, (ω : E)⟫ ∂(volume : Measure E).toSphere =
      (2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ‖x‖ ^ (-(((Module.finrank ℝ E : ℝ) - 2) / 2)) *
        Real.besselJ (((Module.finrank ℝ E : ℝ) - 2) / 2) ‖x‖ := by
  have hκ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have : Nontrivial E := ⟨⟨x, 0, hx⟩⟩
  have h2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have hGb : 0 < Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hsurf : (volume : Measure E).toSphere =
      (volume : Measure E).toSphere univ • TauCeti.Probability.uniformSphereMeasure E := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
      ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
        (measure_ne_top _ _), one_smul]
  have he1 : 1 - (Module.finrank ℝ E : ℝ) / 2 = -(((Module.finrank ℝ E : ℝ) - 2) / 2) := by ring
  have he2 : (Module.finrank ℝ E : ℝ) / 2 - 1 = ((Module.finrank ℝ E : ℝ) - 2) / 2 := by ring
  rw [hsurf, integral_smul_measure, integral_cos_inner_uniformSphereMeasure hd hx,
    TauCeti.toSphere_volume_apply_univ, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    Real.div_rpow hκ.le zero_le_two, Real.mul_rpow zero_le_two Real.pi_pos.le,
    Real.rpow_sub two_pos, Real.rpow_one, he1, he2]
  field_simp

/-- **Antipodal cancellation of the spherical sine integral**: on any finite-dimensional real
inner product space `E` and any `x : E`, `∫_{S} sin ⟪x, ω⟫ dσ(ω) = 0`. -/
theorem integral_toSphere_sin_inner_of_finrank (x : E) :
    ∫ ω : sphere (0 : E) 1, Real.sin ⟪x, (ω : E)⟫ ∂(volume : Measure E).toSphere = 0 := by
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) fun u hu ↦ by simpa using hu
  have hg_meas : Measurable g := (LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _
  have hmap : (volume : Measure E).toSphere.map g = (volume : Measure E).toSphere := by
    have h1 := (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).map_toSphere (volume : Measure E)
    have hvol : (volume : Measure E).map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) = volume :=
      (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).measurePreserving.map_eq
    simpa only [g, hvol] using h1
  have hsym : ∫ ω : sphere (0 : E) 1, Real.sin ⟪x, (ω : E)⟫ ∂(volume : Measure E).toSphere =
      -(∫ ω : sphere (0 : E) 1, Real.sin ⟪x, (ω : E)⟫ ∂(volume : Measure E).toSphere) := by
    conv_lhs => rw [← hmap]
    rw [integral_map hg_meas.aemeasurable (by fun_prop)]
    simp only [g, Subtype.map, LinearIsometryEquiv.coe_neg, inner_neg_right, Real.sin_neg,
      integral_neg]
  linarith

/-- **Spherical exponential integral (`-i` sign) on a general real inner product space** of
dimension `d ≥ 2`: for `x ≠ 0`, `∫_{S^{d-1}} exp (-i ⟪x, ω⟫) dσ(ω)` equals
`(2π) ^ (d / 2) * ‖x‖ ^ (-(d - 2) / 2) * J_{(d - 2) / 2}(‖x‖)`. -/
theorem integral_toSphere_cexp_neg_inner_of_finrank (hd : 2 ≤ Module.finrank ℝ E) {x : E}
    (hx : x ≠ 0) :
    ∫ ω : sphere (0 : E) 1, Complex.exp (-Complex.I * (⟪x, (ω : E)⟫ : ℂ))
        ∂(volume : Measure E).toSphere =
      (((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ‖x‖ ^ (-(((Module.finrank ℝ E : ℝ) - 2) / 2)) *
        Real.besselJ (((Module.finrank ℝ E : ℝ) - 2) / 2) ‖x‖ : ℝ) : ℂ) := by
  have hcos_int : Integrable (fun ω : sphere (0 : E) 1 ↦ (Real.cos ⟪x, (ω : E)⟫ : ℂ))
      (volume : Measure E).toSphere :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun ω : sphere (0 : E) 1 ↦ Complex.I * (Real.sin ⟪x, (ω : E)⟫ : ℂ))
      (volume : Measure E).toSphere :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _)
  have hdecomp : (fun ω : sphere (0 : E) 1 ↦ Complex.exp (-Complex.I * (⟪x, (ω : E)⟫ : ℂ))) =
      fun ω : sphere (0 : E) 1 ↦
        (Real.cos ⟪x, (ω : E)⟫ : ℂ) - Complex.I * (Real.sin ⟪x, (ω : E)⟫ : ℂ) := by
    ext ω
    rw [show -Complex.I * (⟪x, (ω : E)⟫ : ℂ) = ((-⟪x, (ω : E)⟫ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [hdecomp, integral_sub hcos_int hsin_int, integral_const_mul]
  have hint_cos : ∫ ω : sphere (0 : E) 1, (Real.cos ⟪x, (ω : E)⟫ : ℂ)
      ∂(volume : Measure E).toSphere =
      ((∫ ω : sphere (0 : E) 1, Real.cos ⟪x, (ω : E)⟫ ∂(volume : Measure E).toSphere : ℝ) : ℂ) :=
    integral_ofReal
  have hint_sin : ∫ ω : sphere (0 : E) 1, (Real.sin ⟪x, (ω : E)⟫ : ℂ)
      ∂(volume : Measure E).toSphere =
      ((∫ ω : sphere (0 : E) 1, Real.sin ⟪x, (ω : E)⟫ ∂(volume : Measure E).toSphere : ℝ) : ℂ) :=
    integral_ofReal
  rw [hint_cos, hint_sin, integral_toSphere_sin_inner_of_finrank x, Complex.ofReal_zero, mul_zero,
    sub_zero, integral_toSphere_cos_inner_of_finrank hd hx]

/-- **Spherical exponential integral (`+i` sign) on a general real inner product space** of
dimension `d ≥ 2`: for `x ≠ 0`, `∫_{S^{d-1}} exp (i ⟪x, ω⟫) dσ(ω)` equals
`(2π) ^ (d / 2) * ‖x‖ ^ (-(d - 2) / 2) * J_{(d - 2) / 2}(‖x‖)`. -/
theorem integral_toSphere_cexp_pos_inner_of_finrank (hd : 2 ≤ Module.finrank ℝ E) {x : E}
    (hx : x ≠ 0) :
    ∫ ω : sphere (0 : E) 1, Complex.exp (Complex.I * (⟪x, (ω : E)⟫ : ℂ))
        ∂(volume : Measure E).toSphere =
      (((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ‖x‖ ^ (-(((Module.finrank ℝ E : ℝ) - 2) / 2)) *
        Real.besselJ (((Module.finrank ℝ E : ℝ) - 2) / 2) ‖x‖ : ℝ) : ℂ) := by
  have hneg := integral_toSphere_cexp_neg_inner_of_finrank hd (neg_ne_zero.mpr hx)
  rw [norm_neg] at hneg
  refine Eq.trans ?_ hneg
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [inner_neg_left, Complex.ofReal_neg]
  congr 1
  ring

end SphericalBessel

/-- **`n`-dimensional spherical Bessel integral (`-i` sign)**: for `n ≥ 2` and nonzero
`x : EuclideanSpace ℝ (Fin n)`, `∫_{S^{n-1}} exp (-i ⟪x, ω⟫) dσ(ω)` equals
`(2π) ^ (n / 2) * ‖x‖ ^ (-(n - 2) / 2) * J_{(n - 2) / 2}(‖x‖)`. -/
theorem integral_toSphere_cexp_neg_inner {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Complex.exp (-Complex.I * (⟪x, (ω : EuclideanSpace ℝ (Fin n))⟫ : ℂ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (((2 * π) ^ ((n : ℝ) / 2) * ‖x‖ ^ (-(((n : ℝ) - 2) / 2)) *
        Real.besselJ (((n : ℝ) - 2) / 2) ‖x‖ : ℝ) : ℂ) := by
  simpa only [finrank_euclideanSpace_fin] using
    integral_toSphere_cexp_neg_inner_of_finrank (E := EuclideanSpace ℝ (Fin n))
      (by rwa [finrank_euclideanSpace_fin]) hx

/-- **`n`-dimensional spherical Bessel integral (`+i` sign)**: for `n ≥ 2` and nonzero
`x : EuclideanSpace ℝ (Fin n)`, `∫_{S^{n-1}} exp (i ⟪x, ω⟫) dσ(ω)` equals
`(2π) ^ (n / 2) * ‖x‖ ^ (-(n - 2) / 2) * J_{(n - 2) / 2}(‖x‖)`. -/
theorem integral_toSphere_cexp_pos_inner {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Complex.exp (Complex.I * (⟪x, (ω : EuclideanSpace ℝ (Fin n))⟫ : ℂ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (((2 * π) ^ ((n : ℝ) / 2) * ‖x‖ ^ (-(((n : ℝ) - 2) / 2)) *
        Real.besselJ (((n : ℝ) - 2) / 2) ‖x‖ : ℝ) : ℂ) := by
  simpa only [finrank_euclideanSpace_fin] using
    integral_toSphere_cexp_pos_inner_of_finrank (E := EuclideanSpace ℝ (Fin n))
      (by rwa [finrank_euclideanSpace_fin]) hx

/-- **Bochner–Hankel radial Fourier transform (`-i` physics sign)**: for `n ≥ 2`, an integrable
radial function `x ↦ g ‖x‖` on `EuclideanSpace ℝ (Fin n)`, and `ξ ≠ 0`,
`∫ x, exp (-i ⟪x, ξ⟫) * g ‖x‖` equals
`(2π) ^ (n / 2) * ‖ξ‖ ^ (-(n - 2) / 2) * ∫_{r > 0} g(r) J_{(n-2)/2}(r ‖ξ‖) r ^ (n / 2) dr`. -/
theorem fourierPhys_radial {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * g ‖x‖ =
      (((2 * π) ^ ((n : ℝ) / 2) * ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ (((n : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨ξ, 0, hξ⟩⟩
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hint : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * g ‖x‖)
      volume := by
    refine Integrable.bdd_mul (c := 1) hg (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [show -Complex.I * (⟪x, ξ⟫ : ℂ) = ((-⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint, finrank_euclideanSpace_fin,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hrξ : r • ξ ≠ 0 := smul_ne_zero hr.ne' hξ
  have hnorm_rξ : ‖r • ξ‖ = r * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hsphere : ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Complex.exp (-Complex.I * (⟪r • (ω : EuclideanSpace ℝ (Fin n)), ξ⟫ : ℂ)) *
          g ‖r • (ω : EuclideanSpace ℝ (Fin n))‖
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (((2 * π) ^ ((n : ℝ) / 2) * (r * ‖ξ‖) ^ (-(((n : ℝ) - 2) / 2)) *
        Real.besselJ (((n : ℝ) - 2) / 2) (r * ‖ξ‖) : ℝ) : ℂ) * g r := by
    have hfun : (fun ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Complex.exp (-Complex.I * (⟪r • (ω : EuclideanSpace ℝ (Fin n)), ξ⟫ : ℂ)) *
            g ‖r • (ω : EuclideanSpace ℝ (Fin n))‖) =
        fun ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Complex.exp (-Complex.I * (⟪r • ξ, (ω : EuclideanSpace ℝ (Fin n))⟫ : ℂ)) * g r := by
      ext ω
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere ω, mul_one,
        inner_smul_left, inner_smul_left, real_inner_comm]
    rw [hfun, integral_mul_const, integral_toSphere_cexp_neg_inner hn hrξ, hnorm_rξ]
  rw [hsphere, Complex.real_smul]
  have hr_pow : r ^ (n - 1) * (r * ‖ξ‖) ^ (-(((n : ℝ) - 2) / 2)) =
      ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) * r ^ ((n : ℝ) / 2) := by
    rw [Real.mul_rpow hr.le hξ_pos.le, ← Real.rpow_natCast r (n - 1),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    calc r ^ ((n : ℝ) - 1) * (r ^ (-(((n : ℝ) - 2) / 2)) * ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)))
        = ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) * (r ^ ((n : ℝ) - 1) * r ^ (-(((n : ℝ) - 2) / 2))) := by
          ring
      _ = ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) * r ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_add hr]
          congr 2
          ring
  push_cast
  calc ((r : ℂ) ^ (n - 1)) *
        ((((2 * π) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          (((r * ‖ξ‖) ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
          (Real.besselJ (((n : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) * g r)
      = (((2 * π) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          (((r ^ (n - 1) * (r * ‖ξ‖) ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ)) *
          g r * (Real.besselJ (((n : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) := by
        push_cast; ring
    _ = (((2 * π) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ((‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) * r ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          g r * (Real.besselJ (((n : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) := by
        rw [hr_pow]
    _ = (((2 * π) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * ((‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
          (g r * (Real.besselJ (((n : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ)) := by
        push_cast; ring

/-- **Bochner–Hankel radial Fourier transform (`+i` physics sign)**: for `n ≥ 2`, an integrable
radial function `x ↦ g ‖x‖` on `EuclideanSpace ℝ (Fin n)`, and `ξ ≠ 0`,
`∫ x, exp (i ⟪x, ξ⟫) * g ‖x‖` equals
`(2π) ^ (n / 2) * ‖ξ‖ ^ (-(n - 2) / 2) * ∫_{r > 0} g(r) J_{(n-2)/2}(r ‖ξ‖) r ^ (n / 2) dr`. -/
theorem fourierPhys_pos_radial {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * g ‖x‖ =
      (((2 * π) ^ ((n : ℝ) / 2) * ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ (((n : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  have hneg := fourierPhys_radial hn hg (neg_ne_zero.mpr hξ)
  rw [norm_neg] at hneg
  refine Eq.trans ?_ hneg
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_neg_right, Complex.ofReal_neg]
  congr 2
  ring

/-- **Bochner–Hankel radial formula for Mathlib's Fourier transform `𝓕`**: for `n ≥ 2`, an
integrable radial function `x ↦ g ‖x‖` on `EuclideanSpace ℝ (Fin n)`, and `ξ ≠ 0`,
`𝓕 (fun x ↦ g ‖x‖) ξ` equals
`2π * ‖ξ‖ ^ (-(n - 2) / 2) * ∫_{r > 0} g(r) J_{(n-2)/2}(2π r ‖ξ‖) r ^ (n / 2) dr`. -/
theorem fourier_radial {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) ξ =
      ((2 * π * ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have h2piξ : (2 * π) • ξ ≠ 0 := smul_ne_zero h2pi.ne' hξ
  have hnorm : ‖(2 * π) • ξ‖ = 2 * π * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg h2pi.le]
  have hbridge : 𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) ξ =
      ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Complex.I * (⟪x, (2 * π) • ξ⟫ : ℂ)) * g ‖x‖ := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_smul_right, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [hbridge, fourierPhys_radial hn hg h2piξ, hnorm]
  have hpref : (2 * π) ^ ((n : ℝ) / 2) * (2 * π * ‖ξ‖) ^ (-(((n : ℝ) - 2) / 2)) =
      2 * π * ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) := by
    rw [Real.mul_rpow h2pi.le hξ_pos.le, ← mul_assoc, ← Real.rpow_add h2pi,
      show (n : ℝ) / 2 + -(((n : ℝ) - 2) / 2) = 1 by ring, Real.rpow_one]
  rw [hpref]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [show r * (2 * π * ‖ξ‖) = 2 * π * r * ‖ξ‖ by ring]

/-- **Bochner–Hankel radial formula for Mathlib's inverse Fourier transform `𝓕⁻`**: for `n ≥ 2`,
an integrable radial function `x ↦ g ‖x‖` on `EuclideanSpace ℝ (Fin n)`, and `ξ ≠ 0`,
`𝓕⁻ (fun x ↦ g ‖x‖) ξ` equals
`2π * ‖ξ‖ ^ (-(n - 2) / 2) * ∫_{r > 0} g(r) J_{(n-2)/2}(2π r ‖ξ‖) r ^ (n / 2) dr`. -/
theorem fourierInv_radial {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    𝓕⁻ (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) ξ =
      ((2 * π * ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_radial hn hg (neg_ne_zero.mpr hξ), norm_neg]

/-- **Three-dimensional radial Fourier sine formula (`-i` physics sign)**: for an integrable radial
function `x ↦ g ‖x‖` on `EuclideanSpace ℝ (Fin 3)` and `ξ ≠ 0`,
`∫ x, exp (-i ⟪x, ξ⟫) * g ‖x‖ = (4π / ‖ξ‖) * ∫_{r > 0} g(r) sin(r ‖ξ‖) r dr`. -/
theorem fourierPhys_radial_finThree {g : ℝ → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * g ‖x‖ =
      ((4 * π / ‖ξ‖ : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ), g r * (Real.sin (r * ‖ξ‖) : ℂ) * (r : ℂ) := by
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [fourierPhys_radial (n := 3) (by norm_num) hg hξ, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hord : (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 := by norm_num
  have hdim : ((3 : ℕ) : ℝ) / 2 = 3 / 2 := by norm_num
  rw [hord, hdim, Real.besselJ_one_half (mul_pos hr hξ_pos)]
  have hreal_fac :
      (2 * π) ^ ((3 : ℝ) / 2) * ‖ξ‖ ^ (-(1 / 2 : ℝ)) * √(2 / (π * (r * ‖ξ‖))) * r ^ ((3 : ℝ) / 2) =
        4 * π / ‖ξ‖ * r := by
    have h2pi : (2 * π) ^ ((3 : ℝ) / 2) = 2 * π * √(2 * π) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add (by positivity), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hr32 : r ^ ((3 : ℝ) / 2) = r * √r := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hr, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hξm : ‖ξ‖ ^ (-(1 / 2 : ℝ)) = (√‖ξ‖)⁻¹ := by
      rw [Real.rpow_neg hξ_pos.le, ← Real.sqrt_eq_rpow]
    have hsq_prod : √(2 * π) * √(2 / (π * (r * ‖ξ‖))) * √r = 2 / √‖ξ‖ := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π),
        ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π * (2 / (π * (r * ‖ξ‖)))),
        show 2 * π * (2 / (π * (r * ‖ξ‖))) * r = 2 ^ 2 / ‖ξ‖ by
          field_simp [Real.pi_ne_zero, hr.ne', hξ_pos.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]
    have hsξ : √‖ξ‖ ≠ 0 := (Real.sqrt_pos.mpr hξ_pos).ne'
    rw [h2pi, hr32, hξm]
    calc 2 * π * √(2 * π) * (√‖ξ‖)⁻¹ * √(2 / (π * (r * ‖ξ‖))) * (r * √r)
        = 2 * π * r * (√‖ξ‖)⁻¹ * (√(2 * π) * √(2 / (π * (r * ‖ξ‖))) * √r) := by ring
      _ = 2 * π * r * (√‖ξ‖)⁻¹ * (2 / √‖ξ‖) := by rw [hsq_prod]
      _ = 4 * π / ‖ξ‖ * r := by
          field_simp [hsξ, hξ_pos.ne']
          rw [Real.sq_sqrt hξ_pos.le]
          ring
  have hc_fac :
      (((2 * π) ^ ((3 : ℝ) / 2) * ‖ξ‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (g r * ((√(2 / (π * (r * ‖ξ‖))) * Real.sin (r * ‖ξ‖) : ℝ) : ℂ) *
          ((r ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) =
      (((2 * π) ^ ((3 : ℝ) / 2) * ‖ξ‖ ^ (-(1 / 2 : ℝ)) * √(2 / (π * (r * ‖ξ‖))) *
          r ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (g r * (Real.sin (r * ‖ξ‖) : ℂ)) := by
    push_cast
    ring
  rw [hc_fac, hreal_fac]
  push_cast
  ring

/-- **Three-dimensional radial Fourier sine formula (`+i` physics sign)**: for an integrable radial
function `x ↦ g ‖x‖` on `EuclideanSpace ℝ (Fin 3)` and `ξ ≠ 0`,
`∫ x, exp (i ⟪x, ξ⟫) * g ‖x‖ = (4π / ‖ξ‖) * ∫_{r > 0} g(r) sin(r ‖ξ‖) r dr`. -/
theorem fourierPhys_pos_radial_finThree {g : ℝ → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * g ‖x‖ =
      ((4 * π / ‖ξ‖ : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ), g r * (Real.sin (r * ‖ξ‖) : ℂ) * (r : ℂ) := by
  have hneg := fourierPhys_radial_finThree hg (neg_ne_zero.mpr hξ)
  rw [norm_neg] at hneg
  refine Eq.trans ?_ hneg
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_neg_right, Complex.ofReal_neg]
  congr 2
  ring

/-- **Three-dimensional Gaussian radial Fourier witness**: for every nonzero
`ξ : EuclideanSpace ℝ (Fin 3)`, the physics Fourier transform of `x ↦ exp (-‖x‖ ^ 2 / 2)` equals
both `(2π) ^ (3 / 2) * exp (-‖ξ‖ ^ 2 / 2)` and the 3D Bochner–Hankel sine integral
`(4π / ‖ξ‖) * ∫_{r > 0} exp (-r ^ 2 / 2) sin(r ‖ξ‖) r dr`. -/
theorem fourierPhys_gaussian_finThree {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    (∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * (Real.exp (-‖x‖ ^ 2 / 2) : ℂ) =
      (((2 * π) ^ ((3 : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) : ℝ) : ℂ)) ∧
    (∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * (Real.exp (-‖x‖ ^ 2 / 2) : ℂ) =
      ((4 * π / ‖ξ‖ : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          (Real.exp (-r ^ 2 / 2) : ℂ) * (Real.sin (r * ‖ξ‖) : ℂ) * (r : ℂ)) := by
  have hgauss_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) volume := by
    have h0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin 3)) (b := (1 / 2 : ℂ)) (by norm_num) 0 0
    refine h0.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  refine ⟨?_, fourierPhys_radial_finThree (g := fun r ↦ (Real.exp (-r ^ 2 / 2) : ℂ)) hgauss_int hξ⟩
  have hfourier := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 3))
    (b := (1 / 2 : ℂ)) (by norm_num) ((2 * π)⁻¹ • ξ)
  have h2pi_ne : (2 * π : ℝ) ≠ 0 := by positivity
  have hlhs : 𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (-(1 / 2 : ℂ) * ↑‖x‖ ^ 2))
      ((2 * π)⁻¹ • ξ) =
      ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * (Real.exp (-‖x‖ ^ 2 / 2) : ℂ) := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_smul_right, smul_eq_mul, Complex.ofReal_exp]
    have hreal : -2 * π * ((2 * π)⁻¹ * ⟪x, ξ⟫) = -⟪x, ξ⟫ := by field_simp [h2pi_ne]
    rw [hreal]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [← hlhs, hfourier, finrank_euclideanSpace_fin]
  have hcpow : ((π : ℂ) / (1 / 2 : ℂ)) ^ (((3 : ℕ) : ℂ) / 2) =
      (((2 * π) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (π : ℂ) / (1 / 2 : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      show ((3 : ℕ) : ℂ) / 2 = (((3 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow (by positivity)]
  have hexp_arg : -(π : ℂ) ^ 2 * (‖(2 * π)⁻¹ • ξ‖ : ℂ) ^ 2 / (1 / 2 : ℂ) =
      ((-‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hcpow, hexp_arg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

/-- **Gaussian radial sine integral evaluation** deduced from the 3D Bochner–Hankel formula:
for every `k > 0`,
`∫_{r > 0} exp (-r ^ 2 / 2) * sin (r * k) * r dr = √(π / 2) * k * exp (-k ^ 2 / 2)`. -/
theorem integral_Ioi_exp_neg_sq_div_two_mul_sin_mul {k : ℝ} (hk : 0 < k) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * Real.sin (r * k) * r =
      √(π / 2) * k * Real.exp (-k ^ 2 / 2) := by
  let ξ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 k
  have hξ_norm : ‖ξ‖ = k := by
    simp [ξ, PiLp.norm_single, abs_of_pos hk]
  have hξ : ξ ≠ 0 := fun h ↦ by simp [h] at hξ_norm; linarith
  obtain ⟨h1, h2⟩ := fourierPhys_gaussian_finThree hξ
  have heq := h1.symm.trans h2
  rw [hξ_norm] at heq
  have hre := congrArg Complex.re heq
  have hrhs_re : (((4 * π / k : ℝ) : ℂ) *
      ∫ r in Ioi (0 : ℝ), (Real.exp (-r ^ 2 / 2) : ℂ) * (Real.sin (r * k) : ℂ) * (r : ℂ)).re =
      (4 * π / k) * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * Real.sin (r * k) * r := by
    have hfun : (fun r : ℝ ↦ (Real.exp (-r ^ 2 / 2) : ℂ) * (Real.sin (r * k) : ℂ) * (r : ℂ)) =
        fun r : ℝ ↦ ((Real.exp (-r ^ 2 / 2) * Real.sin (r * k) * r : ℝ) : ℂ) := by
      ext r; push_cast; ring
    have hint : ∫ r in Ioi (0 : ℝ), ((Real.exp (-r ^ 2 / 2) * Real.sin (r * k) * r : ℝ) : ℂ) =
        ((∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * Real.sin (r * k) * r : ℝ) : ℂ) :=
      integral_ofReal
    rw [hfun, hint, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Complex.ofReal_re, hrhs_re] at hre
  have hfac : (4 * π / k) ≠ 0 := by positivity
  have hpow : (2 * π) ^ ((3 : ℝ) / 2) = 4 * π * √(π / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have hsq : √(2 * π) = 2 * √(π / 2) := by
      rw [show (2 : ℝ) * π = 2 ^ 2 * (π / 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two]
    rw [hsq]
    ring
  apply mul_left_cancel₀ hfac
  rw [← hre, hpow]
  field_simp [hk.ne']

end MeasureTheory

end
