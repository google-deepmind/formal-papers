/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicPotential.Basic
public import PaperLib.Probability.Distributions.EquilibriumArcsine
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Exact Logarithmic Potentials of the Arcsine and Uniform Measures on `[-1, 1]`

Closed-form logarithmic potentials, boundary-maximum theorems on Bernstein ellipses
`∂E_ρ`, strict sharpness inequalities, and concrete witnesses for the equilibrium arcsine measure
`ProbabilityTheory.equilibriumArcsineMeasure` and the normalized Lebesgue measure
`TauCeti.Probability.uniformMeasure (-1) 1` on `[-1, 1]`.

## Main declarations

* `MeasureTheory.logPotential_equilibriumArcsineMeasure_joukowsky`,
  `MeasureTheory.logPotential_equilibriumArcsineMeasure_of_mem_Icc`,
  `MeasureTheory.logPotential_equilibriumArcsineMeasure_on_boundary`,
  `MeasureTheory.logPotential_equilibriumArcsineMeasure_of_one_lt`
* `MeasureTheory.uniformMeasure_neg_one_one_eq_smul_Icc`,
  `MeasureTheory.logPotential_uniformMeasure_Ioo`,
  `MeasureTheory.logPotential_uniformMeasure_one`,
  `MeasureTheory.logPotential_uniformMeasure_neg_one`,
  `MeasureTheory.logPotential_uniformMeasure_of_one_lt`,
  `MeasureTheory.logPotential_uniformMeasure_bounds_Icc`,
  `MeasureTheory.logPotential_uniformMeasure_I_mul_semiMinor`,
  `MeasureTheory.neg_log_div_two_lt_logPotential_uniformMeasure_I_mul_semiMinor`,
  `MeasureTheory.logPotential_uniformMeasure_le_I_mul_semiMinor_on_boundary`,
  `MeasureTheory.logPotential_uniformMeasure_I_mul_semiMinor_lt_neg_log_semiMinor`
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal Real

/-! ### Equilibrium arcsine logarithmic potential -/

namespace MeasureTheory

/-- **Equilibrium arcsine logarithmic potential**:
$U^{\mu_{\mathrm{arcsine}}}(J(w)) = \log 2 - \log \|w\|$ for $1 \le \|w\|$. -/
theorem logPotential_equilibriumArcsineMeasure_joukowsky {w : ℂ} (hw : 1 ≤ ‖w‖) :
    logPotential equilibriumArcsineMeasure (Complex.joukowsky w) = Real.log 2 - Real.log ‖w‖ := by
  have hw0 : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw0
  rw [logPotential_def, integral_equilibriumArcsineMeasure_eq_integral_cos]
  have hfac (θ : ℝ) : Complex.joukowsky w - (Real.cos θ : ℂ) =
      (circleMap 0 1 θ - w) * (circleMap 0 1 (-θ) - w) / (2 * w) := by
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [Complex.joukowsky_def, show circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) by
        simp [circleMap], show circleMap 0 1 (-θ) = Complex.exp (-((θ : ℂ) * Complex.I)) by
        simp [circleMap], Complex.ofReal_cos, Complex.cos, neg_mul]
    field_simp [hw_ne]; linear_combination -hexp
  have hint_pos : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 1 θ - w‖)
      volume 0 (2 * Real.pi) :=
    show CircleIntegrable (fun z : ℂ ↦ Real.log ‖z - w‖) 0 1 by fun_prop
  have hint_neg : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 1 (-θ) - w‖)
      volume 0 (2 * Real.pi) := by
    have hcomp := hint_pos.comp_sub_left (2 * Real.pi); rw [sub_zero, sub_self] at hcomp
    exact hcomp.symm.congr fun θ _ ↦ by
      rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, periodic_circleMap 0 1 (-θ)]
  have hae_exp (s : ℝ → ℝ) (hs : ∀ x, s (s x) = x) :
      ∀ᵐ θ : ℝ ∂volume, circleMap 0 1 (s θ) - w ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (t := Set.range fun k : ℤ ↦ s (w.arg + 2 * Real.pi * k))
      (fun θ hθ ↦ ?_) ((Set.countable_range _).measure_zero volume)
    have heq : Complex.exp ((s θ : ℂ) * Complex.I) = w := by
      simpa [circleMap] using sub_eq_zero.mp (not_not.mp hθ)
    have hnw : ‖w‖ = 1 := by rw [← heq, Complex.norm_exp_ofReal_mul_I]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (heq.trans (by simpa [hnw] using Complex.norm_mul_exp_arg_mul_I w :
        Complex.exp ((w.arg : ℂ) * Complex.I) = w).symm)
    have hseq : s θ = w.arg + 2 * Real.pi * k := Complex.ofReal_injective
      (mul_right_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hk))
    exact ⟨k, by dsimp only; rw [← hseq, hs]⟩
  have hae_pos : ∀ᵐ θ : ℝ ∂volume, circleMap 0 1 θ - w ≠ 0 := hae_exp id fun _ ↦ rfl
  have hae_neg : ∀ᵐ θ : ℝ ∂volume, circleMap 0 1 (-θ) - w ≠ 0 := hae_exp Neg.neg neg_neg
  have hae_eq : (fun θ : ℝ ↦ -Real.log ‖Complex.joukowsky w - (Real.cos θ : ℂ)‖) =ᵐ[volume]
      fun θ : ℝ ↦ Real.log 2 + Real.log ‖w‖ - Real.log ‖circleMap 0 1 θ - w‖ -
        Real.log ‖circleMap 0 1 (-θ) - w‖ := by
    filter_upwards [hae_pos, hae_neg] with θ h1 h2
    rw [hfac θ, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
      Real.log_div (mul_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2)).ne'
        (mul_pos two_pos hw0).ne',
      Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2),
      Real.log_mul two_ne_zero hw0.ne']; ring
  have hint_full : IntervalIntegrable
      (fun θ : ℝ ↦ -Real.log ‖Complex.joukowsky w - (Real.cos θ : ℂ)‖) volume 0 (2 * Real.pi) :=
    ((intervalIntegrable_const.sub hint_pos).sub hint_neg).congr_ae (ae_restrict_of_ae hae_eq.symm)
  have hpi_le : 0 ≤ Real.pi := Real.pi_pos.le
  have hhalf : ∫ θ in (0 : ℝ)..Real.pi, -Real.log ‖Complex.joukowsky w - (Real.cos θ : ℂ)‖ =
      (2 : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        -Real.log ‖Complex.joukowsky w - (Real.cos θ : ℂ)‖ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_full.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc_of_le (by linarith) (by linarith))))
      (hint_full.mono_set (uIcc_subset_uIcc
        (Set.mem_uIcc_of_le (by linarith) (by linarith)) Set.right_mem_uIcc))
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ -Real.log ‖Complex.joukowsky w - (Real.cos θ : ℂ)‖) (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    simp_rw [show ∀ θ : ℝ, Real.cos (2 * Real.pi - θ) = Real.cos θ from fun θ ↦ by
      rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg],
      sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp; linarith
  have havg : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 1 θ - w‖ =
      2 * Real.pi * Real.log ‖w‖ := by
    have hc := circleAverage_log_norm_sub_const_eq_posLog (a := w)
    rw [Real.circleAverage, smul_eq_mul,
      Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg w)]; exact hw),
      inv_mul_eq_iff_eq_mul₀ (by positivity)] at hc; exact hc
  have havg_neg : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 1 (-θ) - w‖ =
      2 * Real.pi * Real.log ‖w‖ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ Real.log ‖circleMap 0 1 (-θ) - w‖) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    simp_rw [show ∀ θ : ℝ, circleMap 0 1 (-(2 * Real.pi - θ)) = circleMap 0 1 θ from fun θ ↦ by
      rw [show -(2 * Real.pi - θ) = θ + (-1 : ℤ) • (2 * Real.pi) by simp; ring]
      exact (periodic_circleMap 0 1).zsmul (-1) θ, sub_zero, sub_self] at hcomp
    exact hcomp.symm.trans havg
  rw [hhalf, intervalIntegral.integral_congr_ae (hae_eq.mono fun _ h _ ↦ h),
    show (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.log 2 + Real.log ‖w‖ - Real.log ‖circleMap 0 1 θ - w‖) -
        Real.log ‖circleMap 0 1 (-θ) - w‖) = 2 * Real.pi * (Real.log 2 - Real.log ‖w‖) by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub hint_pos) hint_neg,
        intervalIntegral.integral_sub intervalIntegrable_const hint_pos,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, havg, havg_neg]; ring]
  field_simp [Real.pi_pos.ne']

/-- For every $x \in [-1, 1]$, the equilibrium arcsine logarithmic potential equals $\log 2$. -/
theorem logPotential_equilibriumArcsineMeasure_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    logPotential equilibriumArcsineMeasure (x : ℂ) = Real.log 2 := by
  obtain ⟨w, hw, hJw⟩ : (x : ℂ) ∈ Complex.joukowsky '' sphere (0 : ℂ) 1 := by
    rw [Complex.image_joukowsky_sphere_one]; exact ⟨x, hx, rfl⟩
  have hnw : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  rw [← hJw, logPotential_equilibriumArcsineMeasure_joukowsky hnw.ge, hnw, Real.log_one, sub_zero]

/-- On $\partial \mathcal{E}_\rho$ ($\rho \ge 1$), the arcsine potential is $\log 2 - \log \rho$. -/
theorem logPotential_equilibriumArcsineMeasure_on_boundary {ρ : ℝ} (hρ : 1 ≤ ρ) {z : ℂ}
    (hz : z ∈ Complex.bernsteinEllipseBoundary ρ) :
    logPotential equilibriumArcsineMeasure z = Real.log 2 - Real.log ρ := by
  obtain ⟨w, hnw, rfl⟩ := Complex.mem_bernsteinEllipseBoundary_iff_exists_joukowsky.mp hz
  rw [logPotential_equilibriumArcsineMeasure_joukowsky (hnw.symm ▸ hρ), hnw]

/-- For real $x > 1$, $U^{\mu_{\mathrm{arcsine}}}(x) = \log 2 - \log(x + \sqrt{x^2 - 1})$. -/
theorem logPotential_equilibriumArcsineMeasure_of_one_lt {x : ℝ} (hx : 1 < x) :
    logPotential equilibriumArcsineMeasure (x : ℂ) =
      Real.log 2 - Real.log (x + Real.sqrt (x ^ 2 - 1)) := by
  let r : ℝ := x + Real.sqrt (x ^ 2 - 1)
  have hsq : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hr1 : 1 < r := by dsimp [r]; linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  have hinv : r⁻¹ = x - Real.sqrt (x ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right (by dsimp [r]; nlinarith)
  have hJ : Complex.joukowsky (r : ℂ) = (x : ℂ) := by
    rw [Complex.joukowsky_def, ← Complex.ofReal_inv, hinv]; dsimp only [r]; push_cast; ring
  have hnr : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr1)]
  rw [← hJ, logPotential_equilibriumArcsineMeasure_joukowsky (hnr.symm ▸ hr1.le), hnr]

/-! ### Uniform measure logarithmic potential on `[-1, 1]` -/

/-- `TauCeti.Probability.uniformMeasure (-1) 1 = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1) 1)`. -/
theorem uniformMeasure_neg_one_one_eq_smul_Icc :
    uniformMeasure (-1 : ℝ) 1 = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, Measure.restrict_congr_set Ioc_ae_eq_Icc]; congr 1; norm_num

private lemma logPotential_uniformMeasure_eq_intervalIntegral (z : ℂ) :
    logPotential (uniformMeasure (-1 : ℝ) 1) z =
      (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, -Real.log ‖z - (t : ℂ)‖ := by
  rw [logPotential_def, integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1)]
  norm_num [smul_eq_mul]

private lemma logPotential_uniformMeasure_ofReal (x : ℝ) :
    logPotential (uniformMeasure (-1 : ℝ) 1) (x : ℂ) =
      1 - ((x + 1) * Real.log |x + 1| - (x - 1) * Real.log |x - 1|) / 2 := by
  rw [logPotential_uniformMeasure_eq_intervalIntegral, intervalIntegral.integral_neg]
  simp_rw [show ∀ t : ℝ, Real.log ‖(x : ℂ) - (t : ℂ)‖ = Real.log (x - t) from fun t ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]]
  rw [intervalIntegral.integral_comp_sub_left (f := Real.log) (a := (-1 : ℝ)) (b := 1) x,
    integral_log, Real.log_abs, Real.log_abs, show x - (-1) = x + 1 by ring]; ring

/-- Interior formula ($x \in (-1, 1)$) for the uniform logarithmic potential on $[-1, 1]$. -/
theorem logPotential_uniformMeasure_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    logPotential (uniformMeasure (-1 : ℝ) 1) (x : ℂ) =
      1 - ((x + 1) * Real.log (x + 1) + (1 - x) * Real.log (1 - x)) / 2 := by
  rw [logPotential_uniformMeasure_ofReal, abs_of_pos (by linarith [hx.1]),
    abs_of_neg (by linarith [hx.2]), show -(x - 1) = 1 - x by ring]; ring

/-- Endpoint value $U^{\mu_{\mathrm{unif}}}(1) = 1 - \log 2$. -/
theorem logPotential_uniformMeasure_one :
    logPotential (uniformMeasure (-1 : ℝ) 1) (1 : ℂ) = 1 - Real.log 2 := by
  simpa using logPotential_uniformMeasure_ofReal 1 |>.trans (by norm_num)

/-- Endpoint value $U^{\mu_{\mathrm{unif}}}(-1) = 1 - \log 2$. -/
theorem logPotential_uniformMeasure_neg_one :
    logPotential (uniformMeasure (-1 : ℝ) 1) ((-1 : ℝ) : ℂ) = 1 - Real.log 2 := by
  rw [logPotential_uniformMeasure_ofReal]; norm_num

/-- Exterior formula ($x > 1$) for the uniform logarithmic potential on $[-1, 1]$. -/
theorem logPotential_uniformMeasure_of_one_lt {x : ℝ} (hx : 1 < x) :
    logPotential (uniformMeasure (-1 : ℝ) 1) (x : ℂ) =
      1 - ((x + 1) * Real.log (x + 1) - (x - 1) * Real.log (x - 1)) / 2 := by
  rw [logPotential_uniformMeasure_ofReal, abs_of_pos (by linarith), abs_of_pos (by linarith)]

/-- Sharp bounds $1 - \log 2 \le U^{\mu_{\mathrm{unif}}}(x) \le 1$ on $[-1, 1]$. -/
theorem logPotential_uniformMeasure_bounds_Icc {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    1 - Real.log 2 ≤ logPotential (uniformMeasure (-1 : ℝ) 1) (x : ℂ) ∧
      logPotential (uniformMeasure (-1 : ℝ) 1) (x : ℂ) ≤ 1 := by
  rcases eq_or_lt_of_le hx.1 with rfl | h1
  · rw [logPotential_uniformMeasure_neg_one]; exact ⟨le_rfl, by linarith [Real.log_pos one_lt_two]⟩
  rcases eq_or_lt_of_le hx.2 with rfl | h2
  · rw [Complex.ofReal_one, logPotential_uniformMeasure_one]
    exact ⟨le_rfl, by linarith [Real.log_pos one_lt_two]⟩
  rw [logPotential_uniformMeasure_Ioo ⟨h1, h2⟩]
  have hp : 0 < x + 1 := by linarith
  have hq : 0 < 1 - x := by linarith
  have hge {u : ℝ} (hu : 0 < u) : u - 1 ≤ u * Real.log u := by
    have hm := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hu) hu.le
    rwa [show u * (1 - u⁻¹) = u - 1 by field_simp [hu.ne']] at hm
  exact ⟨by nlinarith [Real.log_le_log hp (by linarith : x + 1 ≤ 2),
      Real.log_le_log hq (by linarith : 1 - x ≤ 2)], by linarith [hge hp, hge hq]⟩

/-- Exact closed form at $i b_\rho$: $1 - \log a_\rho - b_\rho \arctan(b_\rho^{-1})$. -/
theorem logPotential_uniformMeasure_I_mul_semiMinor {ρ : ℝ} (hρ : 1 < ρ) :
    logPotential (uniformMeasure (-1 : ℝ) 1) ((Complex.bernsteinSemiMinor ρ : ℂ) * Complex.I) =
      1 - Real.log (Complex.bernsteinSemiMajor ρ) -
        Complex.bernsteinSemiMinor ρ * Real.arctan (Complex.bernsteinSemiMinor ρ)⁻¹ := by
  set a : ℝ := Complex.bernsteinSemiMajor ρ
  set b : ℝ := Complex.bernsteinSemiMinor ρ
  have hb : 0 < b := Complex.bernsteinSemiMinor_pos hρ
  have hab : a ^ 2 = b ^ 2 + 1 := by
    have := Complex.bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq (zero_lt_one.trans hρ).ne'
    linarith
  rw [logPotential_uniformMeasure_eq_intervalIntegral, intervalIntegral.integral_neg]
  simp_rw [show ∀ t : ℝ, Real.log ‖(b : ℂ) * Complex.I - (t : ℂ)‖ = Real.log (t ^ 2 + b ^ 2) / 2
    from fun t ↦ by
      rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.sub_im, Complex.mul_im]; congr 2; ring]
  let G : ℝ → ℝ := fun t ↦ (t * Real.log (t ^ 2 + b ^ 2) - 2 * t + 2 * b * Real.arctan (t / b)) / 2
  have hderiv (t : ℝ) (_ : t ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt G (Real.log (t ^ 2 + b ^ 2) / 2) t := by
    have hpos : t ^ 2 + b ^ 2 ≠ 0 := (by positivity : 0 < t ^ 2 + b ^ 2).ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + b ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (b ^ 2)
    have h6 := ((((hasDerivAt_id' t).fun_mul (h1.log hpos)).fun_sub
      ((hasDerivAt_id' t).const_mul 2)).fun_add
      (((hasDerivAt_id' t).div_const b).arctan.const_mul (2 * b))).div_const 2
    convert h6 using 1; field_simp [hb.ne', hpos]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((Continuous.log (by fun_prop) fun t ↦ (by positivity : 0 < t ^ 2 + b ^ 2).ne').div_const 2
      ).intervalIntegrable _ _)]
  simp only [G, one_pow, neg_sq, div_eq_mul_inv, one_mul, neg_mul, Real.arctan_neg]
  rw [show (1 : ℝ) + b ^ 2 = a ^ 2 by linarith, Real.log_pow]; norm_num; ring

/-- Strict sharpness at $i b_\rho$: $-\log(\rho / 2) < U^{\mu_{\mathrm{unif}}}(i b_\rho)$. -/
theorem neg_log_div_two_lt_logPotential_uniformMeasure_I_mul_semiMinor {ρ : ℝ} (hρ : 1 < ρ) :
    -Real.log (ρ / 2) < logPotential (uniformMeasure (-1 : ℝ) 1)
      ((Complex.bernsteinSemiMinor ρ : ℂ) * Complex.I) := by
  rw [logPotential_uniformMeasure_I_mul_semiMinor hρ]
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  set x : ℝ := ρ⁻¹
  have hx0 : 0 < x := inv_pos.mpr hρ0
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hρ
  have ha : Real.log (Complex.bernsteinSemiMajor ρ) = Real.log (ρ / 2) + Real.log (1 + x ^ 2) := by
    have ha_eq : Complex.bernsteinSemiMajor ρ = (ρ / 2) * (1 + x ^ 2) := by
      dsimp only [x]; rw [Complex.bernsteinSemiMajor_def]; field_simp [hρ0.ne']
    rw [ha_eq, Real.log_mul (by positivity) (by positivity)]
  have hb : Complex.bernsteinSemiMinor ρ = (1 - x ^ 2) / (2 * x) := by
    dsimp only [x]; rw [Complex.bernsteinSemiMinor_def]; field_simp [hρ0.ne']
  have hatan : Real.arctan (Complex.bernsteinSemiMinor ρ)⁻¹ = 2 * Real.arctan x := by
    rw [hb, inv_div, ← Real.two_mul_arctan (by linarith) hx1]
  let q : ℝ → ℝ := fun t ↦ 2 * t * Real.arctan t - Real.log (1 + t ^ 2)
  have hqd (t : ℝ) : HasDerivAt q (2 * Real.arctan t) t := by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hd : HasDerivAt q ((2 * 1) * Real.arctan t + (2 * t) * (1 / (1 + t ^ 2)) -
        ↑2 * t ^ (2 - 1) / (1 + t ^ 2)) t :=
      (((hasDerivAt_id' t).const_mul 2).fun_mul (Real.hasDerivAt_arctan t)).fun_sub
        (((hasDerivAt_pow 2 t).const_add 1).log hpos.ne')
    convert hd using 1; push_cast; field_simp [hpos.ne']; ring
  have hq_pos (t : ℝ) (ht : 0 < t) : 0 < q t := by
    have hsm : StrictMonoOn q (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun s _ ↦ (hqd s).continuousAt.continuousWithinAt) fun s hs ↦ by
        rw [interior_Ici] at hs; rw [(hqd s).deriv]
        exact mul_pos two_pos (Real.arctan_pos.mpr hs)
    simpa [q] using hsm self_mem_Ici ht.le ht
  let P : ℝ → ℝ := fun t ↦ t * (1 - Real.log (1 + t ^ 2)) - (1 - t ^ 2) * Real.arctan t
  have hPd (t : ℝ) : HasDerivAt P (q t) t := by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hd : HasDerivAt P (1 * (1 - Real.log (1 + t ^ 2)) +
        t * (0 - ↑2 * t ^ (2 - 1) / (1 + t ^ 2)) -
        ((0 - ↑2 * t ^ (2 - 1)) * Real.arctan t + (1 - t ^ 2) * (1 / (1 + t ^ 2)))) t :=
      ((hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub
        (((hasDerivAt_pow 2 t).const_add 1).log hpos.ne'))).fun_sub
        (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).fun_mul
          (Real.hasDerivAt_arctan t))
    convert hd using 1; dsimp only [q]; push_cast; field_simp [hpos.ne']; ring
  have hPx : 0 < P x := by
    have hsm : StrictMonoOn P (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun s _ ↦ (hPd s).continuousAt.continuousWithinAt) fun s hs ↦ by
        rw [interior_Ici] at hs; rw [(hPd s).deriv]; exact hq_pos s hs
    simpa [P] using hsm self_mem_Ici hx0.le hx0
  have hrel : 1 - Real.log (Complex.bernsteinSemiMajor ρ) -
      Complex.bernsteinSemiMinor ρ * Real.arctan (Complex.bernsteinSemiMinor ρ)⁻¹ +
      Real.log (ρ / 2) = P x / x := by
    rw [ha, hatan, hb]; dsimp only [P]; field_simp [hx0.ne']; ring
  linarith [div_pos hPx hx0]

private lemma arctan_add_arctan_ellipse_eq {a b s c : ℝ} (ha1 : 1 < a) (hb : 0 < b)
    (hab : a ^ 2 = b ^ 2 + 1) (hs0 : 0 ≤ s) (hs1 : s < 1) (hc : 0 < c) (hc2 : c ^ 2 = 1 - s ^ 2) :
    Real.arctan ((1 - a * s) / (b * c)) + Real.arctan ((1 + a * s) / (b * c)) =
      2 * Real.arctan (c / b) := by
  set y : ℝ := b * c
  have hy : 0 < y := mul_pos hb hc
  set α : ℝ := Real.arctan ((1 - a * s) / y)
  set β : ℝ := Real.arctan ((1 + a * s) / y)
  set γ : ℝ := Real.arctan (c / b)
  have hams : 0 < a - s := by linarith
  have haps : 0 < a + s := by linarith
  have ha2s2_pos : 0 < a ^ 2 - s ^ 2 := by nlinarith
  have hsq {u v : ℝ} (hv : 0 < v) (huv : y ^ 2 + u ^ 2 = v ^ 2) :
      Real.sqrt (1 + (u / y) ^ 2) = v / y := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg hv.le hy.le)]
    field_simp [hy.ne']; linarith
  have hsq1 : Real.sqrt (1 + ((1 - a * s) / y) ^ 2) = (a - s) / y :=
    hsq hams (by dsimp only [y]; nlinarith [hab, hc2])
  have hsq2 : Real.sqrt (1 + ((1 + a * s) / y) ^ 2) = (a + s) / y :=
    hsq haps (by dsimp only [y]; nlinarith [hab, hc2])
  have hsq3 : Real.sqrt (1 + (c / b) ^ 2) = Real.sqrt (a ^ 2 - s ^ 2) / b := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (Real.sqrt_nonneg _) hb.le),
      div_pow (Real.sqrt _), Real.sq_sqrt ha2s2_pos.le]; field_simp [hb.ne']; linarith [hab, hc2]
  have hcα : Real.cos α = y / (a - s) := by rw [Real.cos_arctan, hsq1, one_div_div]
  have hsα : Real.sin α = (1 - a * s) / (a - s) := by
    rw [Real.sin_arctan, hsq1]; field_simp [hy.ne', hams.ne']
  have hcβ : Real.cos β = y / (a + s) := by rw [Real.cos_arctan, hsq2, one_div_div]
  have hsβ : Real.sin β = (1 + a * s) / (a + s) := by
    rw [Real.sin_arctan, hsq2]; field_simp [hy.ne', haps.ne']
  have hcos_eq : Real.cos (α + β) = Real.cos (2 * γ) := by
    rw [Real.cos_add, Real.cos_two_mul, hcα, hsα, hcβ, hsβ, Real.cos_arctan, hsq3,
      one_div_div, div_pow, Real.sq_sqrt ha2s2_pos.le]
    have hden : (a - s) * (a + s) = a ^ 2 - s ^ 2 := by ring
    have hnum : y ^ 2 - (1 - a * s) * (1 + a * s) = 2 * b ^ 2 - (a ^ 2 - s ^ 2) := by
      dsimp only [y]; nlinarith [hab, hc2]
    field_simp [hams.ne', haps.ne', ha2s2_pos.ne']
    linear_combination (a ^ 2 - s ^ 2) * hnum - (2 * b ^ 2 - (a ^ 2 - s ^ 2)) * hden
  have hsin_pos : 0 < Real.sin (α + β) := by
    rw [Real.sin_add, hcα, hsα, hcβ, hsβ, show (1 - a * s) / (a - s) * (y / (a + s)) +
      y / (a - s) * ((1 + a * s) / (a + s)) = (2 * y) / ((a - s) * (a + s)) by
        field_simp [hams.ne', haps.ne']; ring]
    exact div_pos (by positivity) (mul_pos hams haps)
  have hαβ_pos : 0 < α + β := by
    by_contra hle; push Not at hle
    have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle)
      (by linarith [Real.neg_pi_div_two_lt_arctan ((1 - a * s) / y),
        Real.neg_pi_div_two_lt_arctan ((1 + a * s) / y)])
    rw [Real.sin_neg] at this; linarith
  exact Real.injOn_cos ⟨hαβ_pos.le, by
    linarith [Real.arctan_lt_pi_div_two ((1 - a * s) / y),
      Real.arctan_lt_pi_div_two ((1 + a * s) / y)]⟩
    ⟨by linarith [Real.arctan_pos.mpr (div_pos hc hb)],
      by linarith [Real.arctan_lt_pi_div_two (c / b)]⟩ hcos_eq

private lemma two_mul_le_log_one_add_div_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  let g : ℝ → ℝ := fun v ↦ Real.log ((1 + v) / (1 - v)) - 2 * v
  have hg_d (v : ℝ) (hv : v ∈ Icc (0 : ℝ) u) : HasDerivAt g (2 * v ^ 2 / (1 - v ^ 2)) v := by
    have hv1 : 0 < 1 - v := by linarith [hv.2]
    have hv2 : 0 < 1 + v := by linarith [hv.1]
    have hsub := ((((hasDerivAt_id' v).const_add 1).fun_div
      ((hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id' v)) hv1.ne').log
      (div_pos hv2 hv1).ne').fun_sub ((hasDerivAt_id' v).const_mul 2)
    convert hsub using 1; field_simp [hv1.ne', hv2.ne', (by nlinarith [hv1, hv2] : 1 - v ^ 2 ≠ 0)]
    ring
  have hg_mono : MonotoneOn g (Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun v hv ↦ (hg_d v hv).continuousAt.continuousWithinAt)
    (fun v hv ↦ (hg_d v (interior_subset hv)).differentiableAt.differentiableWithinAt) fun v hv ↦ by
      have hvI := interior_subset hv
      rw [(hg_d v hvI).deriv]; exact div_nonneg (by positivity) (by nlinarith [hvI.1, hvI.2])
  have h := hg_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0; simp [g] at h; linarith

/-- **Exact boundary maximum of the uniform potential**:
$U^{\mu_{\mathrm{unif}}}(z) \le U^{\mu_{\mathrm{unif}}}(i b_\rho)$ on $\partial \mathcal{E}_\rho$.
-/
theorem logPotential_uniformMeasure_le_I_mul_semiMinor_on_boundary {ρ : ℝ} (hρ : 1 < ρ)
    {z : ℂ} (hz : z ∈ Complex.bernsteinEllipseBoundary ρ) :
    logPotential (uniformMeasure (-1 : ℝ) 1) z ≤ logPotential (uniformMeasure (-1 : ℝ) 1)
      ((Complex.bernsteinSemiMinor ρ : ℂ) * Complex.I) := by
  set a : ℝ := Complex.bernsteinSemiMajor ρ
  set b : ℝ := Complex.bernsteinSemiMinor ρ
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have ha : 0 < a := Complex.bernsteinSemiMajor_pos hρ0
  have ha1 : 1 < a := Complex.one_lt_bernsteinSemiMajor hρ
  have hb : 0 < b := Complex.bernsteinSemiMinor_pos hρ
  have hab : a ^ 2 = b ^ 2 + 1 := by
    have := Complex.bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq hρ0.ne'; linarith
  obtain ⟨w, hw, rfl⟩ := Complex.mem_bernsteinEllipseBoundary_iff_exists_joukowsky.mp hz
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, circleMap 0 ρ θ = w :=
    ⟨w.arg, by simp [circleMap, ← hw, Complex.norm_mul_exp_arg_mul_I]⟩
  let F : ℝ → ℝ := fun s ↦ ∫ t in (-1 : ℝ)..1, Real.log (t ^ 2 - 2 * a * s * t + b ^ 2 + s ^ 2)
  have hU_eq (φ : ℝ) : logPotential (uniformMeasure (-1 : ℝ) 1)
      (Complex.joukowsky (circleMap 0 ρ φ)) = -(4 : ℝ)⁻¹ * F (|Real.cos φ|) := by
    rw [logPotential_uniformMeasure_eq_intervalIntegral, intervalIntegral.integral_neg]
    have hrew (t : ℝ) : Real.log ‖Complex.joukowsky (circleMap 0 ρ φ) - (t : ℂ)‖ =
        Real.log (t ^ 2 - 2 * a * Real.cos φ * t + b ^ 2 + Real.cos φ ^ 2) / 2 := by
      have hns : ‖Complex.joukowsky (circleMap 0 ρ φ) - (t : ℂ)‖ ^ 2 =
          t ^ 2 - 2 * a * Real.cos φ * t + b ^ 2 + Real.cos φ ^ 2 := by
        rw [Complex.joukowsky_circleMap_eq ρ φ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
          Complex.mul_im]; nlinarith [hab, Real.cos_sq_add_sin_sq φ]
      rw [← hns, Real.log_pow]; ring
    simp_rw [hrew, intervalIntegral.integral_div]
    have hFeven : F (-Real.cos φ) = F (Real.cos φ) := by
      dsimp only [F]; have h := intervalIntegral.integral_comp_neg
        (f := fun t : ℝ ↦ Real.log (t ^ 2 - 2 * a * (-Real.cos φ) * t + b ^ 2 + (-Real.cos φ) ^ 2))
        (a := (-1 : ℝ)) (b := 1)
      rw [neg_neg] at h; rw [← h]
      exact intervalIntegral.integral_congr fun _ _ ↦ by congr 1; ring
    have hFabs : F (|Real.cos φ|) = F (Real.cos φ) :=
      (le_or_gt 0 (Real.cos φ)).elim (fun h ↦ by rw [abs_of_nonneg h])
        (fun h ↦ by rw [abs_of_neg h, hFeven])
    rw [hFabs]; dsimp only [F]; ring
  have hU0 : logPotential (uniformMeasure (-1 : ℝ) 1) ((b : ℂ) * Complex.I) = -(4 : ℝ)⁻¹ * F 0 := by
    simpa [Complex.joukowsky_circleMap_eq ρ (Real.pi / 2)] using hU_eq (Real.pi / 2)
  rw [hU_eq θ, hU0]; suffices F 0 ≤ F (|Real.cos θ|) by linarith
  let Φ : ℝ → ℝ := fun s ↦ 2 * (1 - a * s) * Real.log (a - s) +
    2 * (1 + a * s) * Real.log (a + s) - 4 +
    4 * b * Real.sqrt (1 - s ^ 2) * Real.arctan (Real.sqrt (1 - s ^ 2) / b)
  have hF_eq_Φ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : F s = Φ s := by
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · dsimp only [F, Φ]
      simp_rw [show ∀ t : ℝ, Real.log (t ^ 2 - 2 * a * 1 * t + b ^ 2 + 1 ^ 2) =
          2 * Real.log (a - t) from fun t ↦ by
        rw [show t ^ 2 - 2 * a * 1 * t + b ^ 2 + 1 ^ 2 = (a - t) ^ 2 by nlinarith [hab],
          Real.log_pow]; ring,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (f := Real.log) (a := (-1 : ℝ)) (b := 1) a,
        integral_log]
      simp only [one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_div, Real.arctan_zero, add_zero,
        mul_one]; rw [show a - (-1) = a + 1 by ring]; ring
    · set c : ℝ := Real.sqrt (1 - s ^ 2)
      have hc : 0 < c := Real.sqrt_pos.mpr (by nlinarith [hs.1, hs1])
      have hc2 : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith [hs.1, hs1])
      set y : ℝ := b * c
      have hy : 0 < y := mul_pos hb hc
      let G : ℝ → ℝ := fun t ↦ (t - a * s) * Real.log ((t - a * s) ^ 2 + y ^ 2) - 2 * t +
        2 * y * Real.arctan ((t - a * s) / y)
      have hderivG (t : ℝ) (_ : t ∈ uIcc (-1 : ℝ) 1) :
          HasDerivAt G (Real.log ((t - a * s) ^ 2 + y ^ 2)) t := by
        have hpos : (t - a * s) ^ 2 + y ^ 2 ≠ 0 := (by positivity : 0 < (t - a * s) ^ 2 + y ^ 2).ne'
        have hlin : HasDerivAt (fun u : ℝ ↦ u - a * s) 1 t := (hasDerivAt_id' t).sub_const (a * s)
        have h1 : HasDerivAt (fun u : ℝ ↦ (u - a * s) ^ 2 + y ^ 2) (2 * (t - a * s)) t := by
          simpa using (hlin.fun_pow 2).add_const (y ^ 2)
        have h5 := ((hlin.fun_mul (h1.log hpos)).fun_sub
          ((hasDerivAt_id' t).const_mul 2)).fun_add ((hlin.div_const y).arctan.const_mul (2 * y))
        convert h5 using 1; field_simp [hy.ne', hpos]; ring
      have hFint : F s = G 1 - G (-1) := by
        dsimp only [F]
        simp_rw [show ∀ t : ℝ, t ^ 2 - 2 * a * s * t + b ^ 2 + s ^ 2 = (t - a * s) ^ 2 + y ^ 2 from
          fun _ ↦ by dsimp only [y]; nlinarith [hab, hc2]]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderivG
          ((Continuous.log (by fun_prop) fun t ↦
            (by positivity : 0 < (t - a * s) ^ 2 + y ^ 2).ne').intervalIntegrable _ _)
      have hatan_id := arctan_add_arctan_ellipse_eq ha1 hb hab hs.1 hs1 hc hc2
      rw [hFint]; simp only [G]
      rw [show (1 - a * s) ^ 2 + y ^ 2 = (a - s) ^ 2 by dsimp only [y]; nlinarith [hab, hc2],
        show (-1 - a * s) ^ 2 + y ^ 2 = (a + s) ^ 2 by dsimp only [y]; nlinarith [hab, hc2],
        show (-1 - a * s) / y = -((1 + a * s) / y) by ring, Real.arctan_neg,
        Real.log_pow, Real.log_pow]
      dsimp only [Φ]; push_cast
      rw [show 4 * b * Real.sqrt (1 - s ^ 2) = 4 * y by dsimp only [y, c]; ring]
      change _ = 2 * (1 - a * s) * Real.log (a - s) + 2 * (1 + a * s) * Real.log (a + s) - 4 +
        4 * y * Real.arctan (c / b)
      linear_combination 2 * y * hatan_id
  rw [hF_eq_Φ 0 ⟨le_rfl, zero_le_one⟩, hF_eq_Φ |Real.cos θ| ⟨abs_nonneg _, Real.abs_cos_le_one θ⟩]
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
    ((((continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
      ).continuousOn.mul (ContinuousOn.log (by fun_prop) fun _ hs ↦ by linarith [hs.2])).add
      ((continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))
        ).continuousOn.mul (ContinuousOn.log (by fun_prop) fun _ hs ↦ by linarith [hs.1]))).sub
      continuousOn_const).add (by fun_prop)
  have hΦ_deriv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt Φ
      (2 * a * Real.log ((a + s) / (a - s)) -
        4 * b * (s / Real.sqrt (1 - s ^ 2)) * Real.arctan (Real.sqrt (1 - s ^ 2) / b)) s := by
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hc : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s
    have hc2 : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s.le
    have has_m : 0 < a - s := by linarith [hs.2]
    have has_p : 0 < a + s := by linarith [hs.1]
    have hd1 := (((hasDerivAt_const s (1 : ℝ)).fun_sub
      ((hasDerivAt_id' s).const_mul a)).const_mul 2).fun_mul
      (((hasDerivAt_const s a).fun_sub (hasDerivAt_id' s)).log has_m.ne')
    have hd2 := ((((hasDerivAt_id' s).const_mul a).const_add 1).const_mul 2).fun_mul
      (((hasDerivAt_id' s).const_add a).log has_p.ne')
    have hsqrt_d : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2))
        (-s / Real.sqrt (1 - s ^ 2)) s := by
      have h2 := ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).sqrt h1s.ne'
      convert h2 using 1; field_simp [hc.ne']; ring
    have htot := ((hd1.fun_add hd2).sub_const 4).fun_add
      ((hsqrt_d.const_mul (4 * b)).fun_mul (hsqrt_d.div_const b).arctan)
    convert htot using 1
    rw [Real.log_div has_p.ne' has_m.ne', show 1 + (Real.sqrt (1 - s ^ 2) / b) ^ 2 =
      (a ^ 2 - s ^ 2) / b ^ 2 by field_simp [hb.ne']; linarith [hab, hc2]]
    have ha2s2 : a ^ 2 - s ^ 2 ≠ 0 := by nlinarith [has_m, has_p]
    field_simp [hb.ne', hc.ne', has_m.ne', has_p.ne', ha2s2]
    have hb_id : b ^ 2 + Real.sqrt (1 - s ^ 2) ^ 2 = a ^ 2 - s ^ 2 := by linarith [hab, hc2]
    linear_combination 4 * s * (a + s) * (a - s) * Real.sqrt (1 - s ^ 2) * hb_id -
      4 * s * (a ^ 2 - s ^ 2) * Real.sqrt (1 - s ^ 2) * hc2
  have hΦ_mono : MonotoneOn Φ (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hΦ_cont
    (fun s hs ↦ by
      rw [interior_Icc] at hs; exact (hΦ_deriv s hs).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hΦ_deriv s hs).deriv]
      have hs0 : 0 < s := hs.1
      have hc : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])
      have h1 := mul_le_mul_of_nonneg_left (Real.arctan_le_self (div_nonneg hc.le hb.le))
        (by positivity : 0 ≤ 4 * b * (s / Real.sqrt (1 - s ^ 2)))
      rw [show 4 * b * (s / Real.sqrt (1 - s ^ 2)) * (Real.sqrt (1 - s ^ 2) / b) = 4 * s by
        field_simp [hb.ne', hc.ne']] at h1
      have hu := two_mul_le_log_one_add_div_one_sub
        (div_nonneg hs0.le ha.le) ((div_lt_one ha).mpr (hs.2.trans ha1))
      rw [show (1 + s / a) / (1 - s / a) = (a + s) / (a - s) by
        field_simp [ha.ne', (by linarith [hs.2] : a - s ≠ 0)]] at hu
      have hm := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * a)
      rw [show 2 * a * (2 * (s / a)) = 4 * s by field_simp [ha.ne']; ring] at hm; linarith
  exact hΦ_mono ⟨le_rfl, zero_le_one⟩ ⟨abs_nonneg _, Real.abs_cos_le_one θ⟩ (abs_nonneg _)

/-- Sharp upper bound $U^{\mu_{\mathrm{unif}}}(i b_\rho) < -\log b_\rho$ for every $\rho > 1$. -/
theorem logPotential_uniformMeasure_I_mul_semiMinor_lt_neg_log_semiMinor {ρ : ℝ} (hρ : 1 < ρ) :
    logPotential (uniformMeasure (-1 : ℝ) 1) ((Complex.bernsteinSemiMinor ρ : ℂ) * Complex.I) <
      -Real.log (Complex.bernsteinSemiMinor ρ) := by
  rw [logPotential_uniformMeasure_I_mul_semiMinor hρ]
  have hb : 0 < Complex.bernsteinSemiMinor ρ := Complex.bernsteinSemiMinor_pos hρ
  have ha : 0 < Complex.bernsteinSemiMajor ρ :=
    Complex.bernsteinSemiMajor_pos (zero_lt_one.trans hρ)
  have hab : Complex.bernsteinSemiMajor ρ ^ 2 = Complex.bernsteinSemiMinor ρ ^ 2 + 1 := by
    have := Complex.bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq (zero_lt_one.trans hρ).ne'
    linarith
  set u : ℝ := (Complex.bernsteinSemiMinor ρ)⁻¹
  have hu : 0 < u := inv_pos.mpr hb
  have hlog_eq : Real.log (Complex.bernsteinSemiMajor ρ) -
      Real.log (Complex.bernsteinSemiMinor ρ) = Real.log (1 + u ^ 2) / 2 := by
    rw [← Real.log_div ha.ne' hb.ne', show Complex.bernsteinSemiMajor ρ /
        Complex.bernsteinSemiMinor ρ = Real.sqrt (1 + u ^ 2) by
          symm; rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
          dsimp only [u]; field_simp [hb.ne']; linarith,
      Real.log_sqrt (by positivity)]
  suffices 1 - Real.arctan u / u < Real.log (1 + u ^ 2) / 2 by
    have hbu : Complex.bernsteinSemiMinor ρ * Real.arctan u = Real.arctan u / u := by
      dsimp only [u]; field_simp [hb.ne']
    linarith
  let g : ℝ → ℝ := fun t ↦ t * (Real.log (1 + t ^ 2) / 2 - 1) + Real.arctan t
  have hg_d (t : ℝ) : HasDerivAt g (Real.log (1 + t ^ 2) / 2) t := by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have h2 : HasDerivAt g
        (1 * (Real.log (1 + t ^ 2) / 2 - 1) + t * (↑2 * t ^ (2 - 1) / (1 + t ^ 2) / 2) +
          1 / (1 + t ^ 2)) t :=
      ((hasDerivAt_id' t).fun_mul
        (((((hasDerivAt_pow 2 t).const_add 1).log hpos.ne').div_const 2).sub_const 1)).fun_add
        (Real.hasDerivAt_arctan t)
    convert h2 using 1; push_cast; field_simp [hpos.ne']; ring
  have hg_strict : StrictMonoOn g (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hg_d t).deriv]
      exact div_pos (Real.log_pos (by nlinarith [ht.out])) two_pos
  have hgu : 0 < g u := (by simp [g] : g 0 = 0) ▸ hg_strict self_mem_Ici hu.le hu
  rw [show g u = u * (Real.log (1 + u ^ 2) / 2 - (1 - Real.arctan u / u)) by
    dsimp only [g]; field_simp [hu.ne']; ring] at hgu
  linarith [(mul_pos_iff_of_pos_left hu).mp hgu]

/-! ### Concrete `[Nontrivial]` witnesses -/

/-- Witness: $U^{\mu_{\mathrm{arcsine}}}(0) = \log 2$. -/
theorem logPotential_equilibriumArcsineMeasure_zero :
    logPotential equilibriumArcsineMeasure 0 = Real.log 2 := by
  simpa using logPotential_equilibriumArcsineMeasure_of_mem_Icc (x := 0) (by norm_num)

/-- Witness: $U^{\mu_{\mathrm{arcsine}}}(5/4) = 0$. -/
theorem logPotential_equilibriumArcsineMeasure_five_fourths :
    logPotential equilibriumArcsineMeasure ((5 / 4 : ℝ) : ℂ) = 0 := by
  rw [logPotential_equilibriumArcsineMeasure_of_one_lt (by norm_num),
    show Real.sqrt ((5 / 4 : ℝ) ^ 2 - 1) = 3 / 4 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  norm_num

/-- Witness: $U^{\mu_{\mathrm{unif}}}(0) = 1$. -/
theorem logPotential_uniformMeasure_zero : logPotential (uniformMeasure (-1 : ℝ) 1) 0 = 1 := by
  simpa using logPotential_uniformMeasure_Ioo (x := 0) (by norm_num)

/-- Witness: at $\rho = 2$, $0 = -\log(2/2) < U^{\mu_{\mathrm{unif}}}(i b_2)$. -/
theorem zero_lt_logPotential_uniformMeasure_I_mul_semiMinor_two :
    0 < logPotential (uniformMeasure (-1 : ℝ) 1)
      ((Complex.bernsteinSemiMinor 2 : ℂ) * Complex.I) := by
  simpa using neg_log_div_two_lt_logPotential_uniformMeasure_I_mul_semiMinor (ρ := 2) one_lt_two

end MeasureTheory
