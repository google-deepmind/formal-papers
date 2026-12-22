module

public import PaperLib.Probability.GaussianTail.LogConcavity
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.GaussianTail.SzarekWerner
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.Distributions.RectifiedGaussian.Univariate
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.HasLaw

/-!
# Gaussian Inverse Mills Ratio and Truncated Normal Conditional Expectations

This module builds on the canonical standard Gaussian Mills ratio `ProbabilityTheory.millsRatio`
(`PaperLib.Probability.GaussianTail.MillsRatio`) to define the inverse Mills ratio
`ProbabilityTheory.invMillsRatio` (`λ(z) = φ(z) / (1 - Φ(z))`), establish its reciprocity with
`millsRatio`, derivative ODE `λ'(z) = λ(z)(λ(z) - z)`, analyticity (`ContDiff ℝ n` for all
`n : WithTop ℕ∞`), Sampford's inequality `λ(z)(λ(z) - z) < 1`, global `1`-Lipschitz regularity,
strict monotonicity, lower bound `z < λ(z)`, boundary asymptotics (`M(z) → +∞`, `λ(z) → 0` as
`z → -∞`, `λ(z) → +∞` as `z → +∞`), and closed-form upper-tail conditional expectations of
univariate Gaussian laws (`∫ x ≥ c, x dP = μ + σ * invMillsRatio ((c - μ) / σ)`).

## Main declarations

* `ProbabilityTheory.invMillsRatio`: standard Gaussian inverse Mills ratio `φ(z) / (1 - Φ(z))`.
* `ProbabilityTheory.millsRatio_eq_one_sub_cdf_div`, `ProbabilityTheory.millsRatio_eq_cdf_neg_div`,
  `ProbabilityTheory.invMillsRatio_eq_div_cdf_neg`, `ProbabilityTheory.invMillsRatio_neg`:
  CDF-based formulas for `M(z)` and `λ(z)`.
* `ProbabilityTheory.millsRatio_mul_invMillsRatio`,
  `ProbabilityTheory.invMillsRatio_eq_inv_millsRatio`:
  reciprocity between `M(z)` and `λ(z)`.
* `ProbabilityTheory.invMillsRatio_zero`: `λ(0) = √(2 / π)`.
* `ProbabilityTheory.hasDerivAt_invMillsRatio`, `ProbabilityTheory.deriv_invMillsRatio`,
  `ProbabilityTheory.differentiable_invMillsRatio`, `ProbabilityTheory.contDiff_invMillsRatio`,
  `ProbabilityTheory.continuous_invMillsRatio`, `ProbabilityTheory.lt_invMillsRatio`,
  `ProbabilityTheory.invMillsRatio_mul_sub_lt_one`, `ProbabilityTheory.deriv_invMillsRatio_mem_Ioo`,
  `ProbabilityTheory.strictMono_invMillsRatio`, `ProbabilityTheory.monotone_invMillsRatio`,
  `ProbabilityTheory.lipschitzWith_one_invMillsRatio`:
  differentiability, analyticity, Sampford's bound, `1`-Lipschitzness, and strict monotonicity.
* `ProbabilityTheory.tendsto_millsRatio_atBot`, `ProbabilityTheory.tendsto_invMillsRatio_atBot`,
  `ProbabilityTheory.tendsto_invMillsRatio_atTop`: boundary asymptotics.
* `ProbabilityTheory.condIntegral_gaussianReal_Ici`,
  `ProbabilityTheory.condIntegral_id_of_hasLaw_gaussianReal_Ici`,
  `ProbabilityTheory.condIntegral_id_of_hasLaw_gaussianReal_zero_Ici`,
  `ProbabilityTheory.condIntegral_max_zero_of_hasLaw_gaussianReal_Ici`:
  truncated normal upper-tail conditional expectations.

## References

* Valerii Kremnev, *Critical volatility threshold for log-normal to power-law transition*,
  arXiv:2601.01269 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Definition and Elementary Identities -/

section Definitions

/-- The standard Gaussian inverse Mills ratio `λ(z) = φ(z) / (1 - Φ(z))`. -/
def invMillsRatio (z : ℝ) : ℝ :=
  gaussianPDFReal 0 1 z / (1 - cdf (gaussianReal 0 1) z)

/-- Definitional unfolding of `invMillsRatio`. -/
theorem invMillsRatio_def (z : ℝ) :
    invMillsRatio z = gaussianPDFReal 0 1 z / (1 - cdf (gaussianReal 0 1) z) := by
  unfold invMillsRatio
  rfl

/-- `millsRatio z` in terms of `1 - Φ(z)` and `φ(z)`. -/
theorem millsRatio_eq_one_sub_cdf_div (z : ℝ) :
    millsRatio z = (1 - cdf (gaussianReal 0 1) z) / gaussianPDFReal 0 1 z := by
  rw [millsRatio_def, gaussianQ_eq_one_sub_cdf]

/-- `millsRatio z` equals `Φ(-z) / φ(z)`. -/
theorem millsRatio_eq_cdf_neg_div (z : ℝ) :
    millsRatio z = cdf (gaussianReal 0 1) (-z) / gaussianPDFReal 0 1 z := by
  rw [millsRatio_def, gaussianQ_eq_cdf_neg]

/-- `invMillsRatio z` equals `φ(z) / Φ(-z)`. -/
theorem invMillsRatio_eq_div_cdf_neg (z : ℝ) :
    invMillsRatio z = gaussianPDFReal 0 1 z / cdf (gaussianReal 0 1) (-z) := by
  rw [invMillsRatio_def, cdf_gaussianReal_zero_one_neg]

/-- `invMillsRatio (-z)` equals `φ(z) / Φ(z)`. -/
theorem invMillsRatio_neg (z : ℝ) :
    invMillsRatio (-z) = gaussianPDFReal 0 1 z / cdf (gaussianReal 0 1) z := by
  rw [invMillsRatio_eq_div_cdf_neg, neg_neg, gaussianPDFReal_zero_neg]

/-- The tail probability `1 - Φ(z)` is strictly positive for all `z : ℝ`. -/
theorem one_sub_cdf_gaussianReal_pos (z : ℝ) :
    0 < 1 - cdf (gaussianReal 0 1) z :=
  sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero z)

/-- The inverse Mills ratio is strictly positive for every real `z`. -/
theorem invMillsRatio_pos (z : ℝ) : 0 < invMillsRatio z := by
  rw [invMillsRatio_def]
  exact div_pos (gaussianPDFReal_pos 0 1 z one_ne_zero) (one_sub_cdf_gaussianReal_pos z)

/-- The inverse Mills ratio is nonnegative for every real `z`. -/
theorem invMillsRatio_nonneg (z : ℝ) : 0 ≤ invMillsRatio z :=
  (invMillsRatio_pos z).le

/-- The inverse Mills ratio is nowhere zero on `ℝ`. -/
theorem invMillsRatio_ne_zero (z : ℝ) : invMillsRatio z ≠ 0 :=
  (invMillsRatio_pos z).ne'

/-- Product of `millsRatio` and `invMillsRatio` equals `1`. -/
@[simp]
theorem millsRatio_mul_invMillsRatio (z : ℝ) :
    millsRatio z * invMillsRatio z = 1 := by
  rw [millsRatio_eq_one_sub_cdf_div, invMillsRatio_def]
  have hpdf : gaussianPDFReal 0 1 z ≠ 0 := (gaussianPDFReal_pos 0 1 z one_ne_zero).ne'
  have htail : 1 - cdf (gaussianReal 0 1) z ≠ 0 := (one_sub_cdf_gaussianReal_pos z).ne'
  field_simp [hpdf, htail]

/-- Product of `invMillsRatio` and `millsRatio` equals `1`. -/
@[simp]
theorem invMillsRatio_mul_millsRatio (z : ℝ) :
    invMillsRatio z * millsRatio z = 1 := by
  rw [mul_comm, millsRatio_mul_invMillsRatio]

/-- `invMillsRatio` is the reciprocal of `millsRatio`. -/
theorem invMillsRatio_eq_inv_millsRatio (z : ℝ) :
    invMillsRatio z = (millsRatio z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (invMillsRatio_mul_millsRatio z)

/-- `millsRatio` is the reciprocal of `invMillsRatio`. -/
theorem millsRatio_eq_inv_invMillsRatio (z : ℝ) :
    millsRatio z = (invMillsRatio z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (millsRatio_mul_invMillsRatio z)

/-- Value of the inverse Mills ratio at `0`: `λ(0) = √(2 / π)`. -/
@[simp]
theorem invMillsRatio_zero : invMillsRatio 0 = √(2 / π) := by
  rw [invMillsRatio_eq_inv_millsRatio, millsRatio_zero, ← Real.sqrt_inv, inv_div]

end Definitions

/-! ### 2. Derivatives, Analyticity, Bounds, and Monotonicity -/

section DerivativesAndMonotonicity

open scoped Interval in
private theorem differentiable_complexGaussianUnitIntegral :
    Differentiable ℂ (fun z : ℂ ↦ ∫ u in (0 : ℝ)..1, Complex.exp (-(z * u) ^ 2)) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z u ↦ Complex.exp (-(z * u) ^ 2)
  let F' : ℂ → ℝ → ℂ := fun z u ↦ -(2 * z * (u : ℂ) ^ 2) * Complex.exp (-(z * u) ^ 2)
  let B : ℝ := 2 * (‖z₀‖ + 1) * Real.exp ((‖z₀‖ + 1) ^ 2)
  have hball : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z) (volume.restrict (Ι (0 : ℝ) 1)) := by
    refine Eventually.of_forall fun z ↦ ?_
    exact (by fun_prop : Continuous fun u : ℝ ↦ F z u).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z₀) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ F z₀ u).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι (0 : ℝ) 1)) :=
    (by fun_prop : Continuous fun u : ℝ ↦ F' z₀ u).aestronglyMeasurable
  have hbound : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 →
      ∀ z ∈ Metric.ball z₀ 1, ‖F' z u‖ ≤ B := by
    refine ae_of_all _ fun u hu z hz ↦ ?_
    have hu01 : u ∈ Ioc (0 : ℝ) 1 := by simpa [uIoc_of_le (zero_le_one' ℝ)] using hu
    have hu_norm : ‖(u : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hu01.1.le]
      exact hu01.2
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      calc
        ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 1 := by linarith
    have hzu : ‖z * u‖ ≤ ‖z₀‖ + 1 := by
      rw [norm_mul]
      calc
        ‖z‖ * ‖(u : ℂ)‖ ≤ (‖z₀‖ + 1) * 1 :=
          mul_le_mul hz_norm hu_norm (norm_nonneg _) (by positivity)
        _ = ‖z₀‖ + 1 := mul_one _
    have hexp : ‖Complex.exp (-(z * u) ^ 2)‖ ≤ Real.exp ((‖z₀‖ + 1) ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc
        (-(z * u) ^ 2).re ≤ ‖-(z * u) ^ 2‖ := Complex.re_le_norm _
        _ = ‖z * u‖ ^ 2 := by rw [norm_neg, norm_pow]
        _ ≤ (‖z₀‖ + 1) ^ 2 := by nlinarith [norm_nonneg (z * u)]
    have hcoeff : ‖-(2 * z * (u : ℂ) ^ 2)‖ ≤ 2 * (‖z₀‖ + 1) := by
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [norm_neg, norm_mul, norm_mul, h2, norm_pow]
      have hu2 : ‖(u : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u : ℂ)]
      calc
        2 * ‖z‖ * ‖(u : ℂ)‖ ^ 2 ≤ 2 * (‖z₀‖ + 1) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz_norm (by norm_num)) hu2 (by positivity)
            (by positivity)
        _ = 2 * (‖z₀‖ + 1) := mul_one _
    rw [show F' z u = -(2 * z * (u : ℂ) ^ 2) * Complex.exp (-(z * u) ^ 2) from rfl, norm_mul]
    exact mul_le_mul hcoeff hexp (norm_nonneg _) (by positivity)
  have hdiff : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 →
      ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w ↦ F w u) (F' z u) z := by
    refine ae_of_all _ fun u _ z _ ↦ ?_
    have h1 : HasDerivAt (fun w : ℂ ↦ w * (u : ℂ)) (u : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (u : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ -(w * (u : ℂ)) ^ 2) (-(2 * z * (u : ℂ) ^ 2)) z := by
      convert ((h1.pow 2).neg) using 1
      ring
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(w * (u : ℂ)) ^ 2))
        (Complex.exp (-(z * (u : ℂ)) ^ 2) * -(2 * z * (u : ℂ) ^ 2)) z :=
      (Complex.hasDerivAt_exp (-(z * (u : ℂ)) ^ 2)).comp z h2
    simpa [F, F', mul_comm] using hexp
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int
    hF'_meas hbound intervalIntegrable_const hdiff).2.differentiableAt

/-- Analyticity and `C^n` regularity of `cdf (gaussianReal 0 1)` for all `n : WithTop ℕ∞`. -/
theorem contDiff_cdf_gaussianReal_zero_one {n : WithTop ℕ∞} :
    ContDiff ℝ n (cdf (gaussianReal 0 1)) := by
  have hfun : cdf (gaussianReal 0 1) = fun x : ℝ ↦
      (1 + (2 / Real.sqrt Real.pi) * ((x * (Real.sqrt 2)⁻¹) *
        (∫ u in (0 : ℝ)..1,
          Complex.exp (-((x * (Real.sqrt 2)⁻¹ : ℝ) * u : ℂ) ^ 2)).re)) * 2⁻¹ := by
    ext x
    set y : ℝ := x * (Real.sqrt 2)⁻¹
    have hcomp :
        (∫ u in (0 : ℝ)..1, Complex.exp (-((y : ℂ) * u) ^ 2)).re =
          ∫ u in (0 : ℝ)..1, Real.exp (-(y * u) ^ 2) := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
        ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-((y : ℂ) * u) ^ 2)).intervalIntegrable
          0 1)]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [Complex.reCLM_apply, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    have hscale :
        y * ∫ u in (0 : ℝ)..1, Real.exp (-(y * u) ^ 2) =
          ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) := by
      by_cases hy : y = 0
      · simp [hy]
      · have hmul := intervalIntegral.smul_integral_comp_mul_left
          (fun t : ℝ ↦ Real.exp (-t ^ 2)) y (a := 0) (b := 1)
        simpa [smul_eq_mul, mul_zero, mul_one] using hmul
    rw [cdf_gaussianReal_zero_one, TauCeti.Real.erf_def, hcomp, hscale]
    dsimp only [y]
    rw [div_eq_mul_inv x (Real.sqrt 2)]
    ring
  have hG : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∫ u in (0 : ℝ)..1, Complex.exp (-(z * u) ^ 2)) univ := by
    intro z _
    exact differentiable_complexGaussianUnitIntegral.analyticAt z
  have hre : AnalyticOnNhd ℝ
      (fun t : ℝ ↦ (∫ u in (0 : ℝ)..1, Complex.exp (-((t : ℂ) * u) ^ 2)).re) univ := by
    intro t _
    have h1 : AnalyticAt ℝ
        (fun s : ℝ ↦ ∫ u in (0 : ℝ)..1, Complex.exp (-((s : ℂ) * u) ^ 2)) t :=
      ((hG (t : ℂ) (mem_univ _)).restrictScalars (𝕜 := ℝ)).comp
        ((contDiff_omega_iff_analyticOnNhd.mp Complex.ofRealCLM.contDiff) t (mem_univ _))
    exact ((contDiff_omega_iff_analyticOnNhd.mp Complex.reCLM.contDiff) _ (mem_univ _)).comp h1
  have hcdf_an : AnalyticOnNhd ℝ (cdf (gaussianReal 0 1)) univ := by
    rw [hfun]
    intro x _
    have hy : AnalyticAt ℝ (fun t : ℝ ↦ t * (Real.sqrt 2)⁻¹) x :=
      analyticAt_id.mul analyticAt_const
    have hcomp_an : AnalyticAt ℝ
        (fun t : ℝ ↦
          (∫ u in (0 : ℝ)..1,
            Complex.exp (-(((t * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u) ^ 2)).re) x :=
      AnalyticAt.comp
        (g := fun s : ℝ ↦ (∫ u in (0 : ℝ)..1, Complex.exp (-((s : ℂ) * u) ^ 2)).re)
        (hre (x * (Real.sqrt 2)⁻¹) (mem_univ _)) hy
    exact (analyticAt_const.add (analyticAt_const.mul (hy.mul hcomp_an))).mul analyticAt_const
  exact (contDiff_omega_iff_analyticOnNhd.mpr hcdf_an).of_le le_top

/-- Exact derivative of the inverse Mills ratio: `λ'(z) = λ(z) * (λ(z) - z)`. -/
theorem hasDerivAt_invMillsRatio (z : ℝ) :
    HasDerivAt invMillsRatio (invMillsRatio z * (invMillsRatio z - z)) z := by
  have hinv : HasDerivAt (fun t : ℝ ↦ (millsRatio t)⁻¹)
      (-(z * millsRatio z - 1) / (millsRatio z) ^ 2) z :=
    (hasDerivAt_millsRatio z).inv (millsRatio_pos z).ne'
  have hfun : (fun t : ℝ ↦ (millsRatio t)⁻¹) = invMillsRatio :=
    funext fun t ↦ (invMillsRatio_eq_inv_millsRatio t).symm
  rw [hfun] at hinv
  refine hinv.congr_deriv ?_
  have hm : millsRatio z ≠ 0 := (millsRatio_pos z).ne'
  rw [invMillsRatio_eq_inv_millsRatio]
  field_simp [hm]
  ring

/-- Pointwise `deriv` formula for `invMillsRatio`. -/
@[simp]
theorem deriv_invMillsRatio (z : ℝ) :
    deriv invMillsRatio z = invMillsRatio z * (invMillsRatio z - z) :=
  (hasDerivAt_invMillsRatio z).deriv

/-- Differentiability of `invMillsRatio` on `ℝ`. -/
theorem differentiable_invMillsRatio : Differentiable ℝ invMillsRatio :=
  fun z ↦ (hasDerivAt_invMillsRatio z).differentiableAt

/-- Analyticity and `C^n` regularity of `invMillsRatio` for all `n : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_invMillsRatio {n : WithTop ℕ∞} : ContDiff ℝ n invMillsRatio := by
  rw [show invMillsRatio = fun z ↦ gaussianPDFReal 0 1 z / (1 - cdf (gaussianReal 0 1) z) from
    funext invMillsRatio_def]
  exact (contDiff_gaussianPDFReal 0 1).div (contDiff_const.sub contDiff_cdf_gaussianReal_zero_one)
    fun z ↦ (one_sub_cdf_gaussianReal_pos z).ne'

/-- `invMillsRatio` is continuous on `ℝ`. -/
theorem continuous_invMillsRatio : Continuous invMillsRatio :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_invMillsRatio z).continuousAt

/-- For every `z : ℝ`, `z < λ(z)`. -/
theorem lt_invMillsRatio (z : ℝ) : z < invMillsRatio z := by
  have hm := millsRatio_pos z
  have h := mul_millsRatio_lt_one z
  rw [invMillsRatio_eq_inv_millsRatio, inv_eq_one_div]
  exact (lt_div_iff₀ hm).mpr h

/-- **Sampford's inequality** in inverse Mills ratio form:
`λ(z) * (λ(z) - z) < 1` for every `z : ℝ`. -/
theorem invMillsRatio_mul_sub_lt_one (z : ℝ) :
    invMillsRatio z * (invMillsRatio z - z) < 1 := by
  have hq_pos : 0 < gaussianQ z := gaussianQ_pos z
  have hq_sq : 0 < gaussianQ z ^ 2 := sq_pos_of_pos hq_pos
  have hs := sampford_strict_inequality z
  have hlam : invMillsRatio z = gaussianPDFReal 0 1 z / gaussianQ z := by
    rw [invMillsRatio_def, gaussianQ_eq_one_sub_cdf]
  rw [hlam]
  rw [show (gaussianPDFReal 0 1 z / gaussianQ z) * (gaussianPDFReal 0 1 z / gaussianQ z - z) =
      1 - (gaussianQ z ^ 2 + gaussianQ z * gaussianPDFReal 0 1 z * z -
        gaussianPDFReal 0 1 z ^ 2) / gaussianQ z ^ 2 by
      field_simp [hq_pos.ne']
      ring]
  linarith [div_pos hs hq_sq]

/-- Strict positivity `0 < deriv invMillsRatio z` for every `z : ℝ`. -/
theorem deriv_invMillsRatio_pos (z : ℝ) : 0 < deriv invMillsRatio z := by
  rw [deriv_invMillsRatio]
  exact mul_pos (invMillsRatio_pos z) (sub_pos.mpr (lt_invMillsRatio z))

/-- Strict upper bound `deriv invMillsRatio z < 1` for every `z : ℝ`. -/
theorem deriv_invMillsRatio_lt_one (z : ℝ) : deriv invMillsRatio z < 1 := by
  rw [deriv_invMillsRatio]
  exact invMillsRatio_mul_sub_lt_one z

/-- Open unit-interval enclosure `0 < deriv invMillsRatio z ∧ deriv invMillsRatio z < 1`
for every `z : ℝ`. -/
theorem deriv_invMillsRatio_mem_Ioo (z : ℝ) :
    0 < deriv invMillsRatio z ∧ deriv invMillsRatio z < 1 :=
  ⟨deriv_invMillsRatio_pos z, deriv_invMillsRatio_lt_one z⟩

/-- The inverse Mills ratio is strictly increasing on `ℝ`. -/
theorem strictMono_invMillsRatio : StrictMono invMillsRatio := by
  intro a b hab
  rw [invMillsRatio_eq_inv_millsRatio, invMillsRatio_eq_inv_millsRatio]
  exact (inv_lt_inv₀ (millsRatio_pos a) (millsRatio_pos b)).mpr (strictAnti_millsRatio hab)

/-- The inverse Mills ratio is monotone on `ℝ`. -/
theorem monotone_invMillsRatio : Monotone invMillsRatio :=
  strictMono_invMillsRatio.monotone

/-- **Sampford's global 1-Lipschitz bound**: `invMillsRatio` is 1-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_invMillsRatio : LipschitzWith 1 invMillsRatio := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_invMillsRatio fun z ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs, abs_le]
  have h := deriv_invMillsRatio_mem_Ioo z
  exact ⟨(by linarith [h.1]), h.2.le⟩

/-- Pointwise 1-Lipschitz inequality `|λ(x) - λ(y)| ≤ |x - y|` for `invMillsRatio`. -/
theorem abs_invMillsRatio_sub_le (x y : ℝ) :
    |invMillsRatio x - invMillsRatio y| ≤ |x - y| := by
  simpa [Real.dist_eq] using lipschitzWith_one_invMillsRatio.dist_le_mul x y

end DerivativesAndMonotonicity

/-! ### 3. Asymptotics -/

section Limits

/-- `M(z) → +∞` as `z → -∞`. -/
theorem tendsto_millsRatio_atBot : Tendsto millsRatio atBot atTop := by
  have hnum : Tendsto (fun z : ℝ ↦ 1 - cdf (gaussianReal 0 1) z) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atBot (gaussianReal 0 1))
  have hden : Tendsto (gaussianPDFReal 0 1) atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_gaussianPDFReal_zero_one_atBot,
      Filter.Eventually.of_forall fun z ↦ gaussianPDFReal_pos 0 1 z one_ne_zero⟩
  have hlim : Tendsto (fun z : ℝ ↦
      (1 - cdf (gaussianReal 0 1) z) * (gaussianPDFReal 0 1 z)⁻¹) atBot atTop :=
    Tendsto.pos_mul_atTop one_pos hnum (tendsto_inv_nhdsGT_zero.comp hden)
  exact hlim.congr fun z ↦ by rw [millsRatio_eq_one_sub_cdf_div, div_eq_mul_inv]

/-- `λ(z) → 0` as `z → -∞`. -/
theorem tendsto_invMillsRatio_atBot : Tendsto invMillsRatio atBot (𝓝 0) := by
  have hfn : invMillsRatio = fun z : ℝ ↦ (millsRatio z)⁻¹ :=
    funext invMillsRatio_eq_inv_millsRatio
  rw [hfn]
  exact tendsto_inv_atTop_zero.comp tendsto_millsRatio_atBot

/-- `λ(z) → +∞` as `z → +∞`. -/
theorem tendsto_invMillsRatio_atTop : Tendsto invMillsRatio atTop atTop := by
  have hge : ∀ᶠ z : ℝ in atTop, z ≤ invMillsRatio z :=
    Filter.Eventually.of_forall fun z ↦ (lt_invMillsRatio z).le
  exact tendsto_atTop_mono' atTop hge tendsto_id

end Limits

/-! ### 4. Truncated Normal Upper-Tail Conditional Expectations -/

section ConditionalExpectations

private lemma gaussianReal_eq_map_affine (μ σ : ℝ) :
    gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      (gaussianReal 0 1).map (fun z : ℝ ↦ μ + σ * z) := by
  rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
  exact congrArg (gaussianReal μ) (Nonneg.ext rfl)

private lemma gaussianReal_real_Ici (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ici c) =
      1 - cdf (gaussianReal 0 1) ((c - μ) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  have hc_lt : (gaussianReal μ v).real (Set.Ici c) = (gaussianReal μ v).real (Set.Ioi c) := by
    have hunion : Set.Ici c = Set.Ioi c ∪ {c} := by
      ext x
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    rw [hunion, measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton c) (measure_ne_top _ _) (measure_ne_top _ _)]
    simp [measureReal_def, measure_singleton]
  have hneg : -((c - μ) / σ) = (μ - c) / σ := by ring
  rw [show (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = v from rfl, hc_lt,
    measureReal_Ioi_gaussianReal_eq_cdf μ hv c, hsqrt, ← hneg, cdf_gaussianReal_zero_one_neg]

private lemma setIntegral_Ici_eq_Ioi_gaussianReal_zero_one (z : ℝ) :
    ∫ u in Set.Ici z, u ∂gaussianReal 0 1 = gaussianPDFReal 0 1 z := by
  have : NullSingletonClass (gaussianReal (0 : ℝ) 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h1 : (∫ u in Set.Ici z, u ∂gaussianReal 0 1) =
      ∫ u in Set.Ioi z, u ∂gaussianReal 0 1 := by
    refine setIntegral_congr_set ?_
    have hdiff : Set.Ici z \ Set.Ioi z = {z} := by
      ext u
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_Ioi, Set.mem_singleton_iff, not_lt]
      exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
    have hnull : (gaussianReal 0 1) {z} = 0 := measure_singleton z
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [hdiff]
      exact hnull
    · rw [Set.sdiff_eq_empty.mpr Set.Ioi_subset_Ici_self, measure_empty]
  rw [h1, ← integral_indicator measurableSet_Ioi,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  have hind2 : (fun u : ℝ ↦ gaussianPDFReal 0 1 u * (Set.Ioi z).indicator (fun x : ℝ ↦ x) u) =
      (Set.Ioi z).indicator (fun u : ℝ ↦ u * gaussianPDFReal 0 1 u) := by
    ext u
    by_cases hu : z < u <;> simp [hu, mul_comm]
  rw [hind2, integral_indicator measurableSet_Ioi]
  exact integral_Ioi_mul_gaussianPDFReal_zero_one z

/-- Conditional expectation of a Gaussian random variable `X ~ N(μ, σ²)` given `{c ≤ X}` (`σ > 0`):
`∫ x, x ∂((gaussianReal μ ⟨σ², _⟩)[|Ici c]) = μ + σ * invMillsRatio ((c - μ) / σ)`. -/
theorem condIntegral_gaussianReal_Ici (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    ∫ x, x ∂((gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Ici c]) =
      μ + σ * invMillsRatio ((c - μ) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let z : ℝ := (c - μ) / σ
  have hprob : (gaussianReal μ v).real (Set.Ici c) = 1 - cdf (gaussianReal 0 1) z :=
    gaussianReal_real_Ici μ hσ c
  have hcond :
      ∫ x, x ∂((gaussianReal μ v)[|Set.Ici c]) =
        ((gaussianReal μ v).real (Set.Ici c))⁻¹ * ∫ x in Set.Ici c, x ∂gaussianReal μ v := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def,
      smul_eq_mul]
  have hsetInt :
      ∫ x in Set.Ici c, x ∂gaussianReal μ v =
        μ * (1 - cdf (gaussianReal 0 1) z) + σ * gaussianPDFReal 0 1 z := by
    have hmap : gaussianReal μ v = (gaussianReal 0 1).map (fun u : ℝ ↦ μ + σ * u) :=
      gaussianReal_eq_map_affine μ σ
    have hint_u : Integrable (fun u : ℝ ↦ u) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
    have hcont : Continuous (fun u : ℝ ↦ μ + σ * u) := by fun_prop
    have hmeas_ind : AEStronglyMeasurable ((Set.Ici c).indicator (fun x : ℝ ↦ x))
        ((gaussianReal 0 1).map (fun u : ℝ ↦ μ + σ * u)) :=
      (measurable_id.indicator measurableSet_Ici).aestronglyMeasurable
    rw [hmap, ← integral_indicator measurableSet_Ici,
      integral_map hcont.aemeasurable hmeas_ind]
    have hind : (fun u : ℝ ↦ (Set.Ici c).indicator (fun x : ℝ ↦ x) (μ + σ * u)) =
        (Set.Ici z).indicator (fun u : ℝ ↦ μ + σ * u) := by
      ext u
      by_cases hu : z ≤ u
      · have hcu : c ≤ μ + σ * u := by
          have := (div_le_iff₀ hσ).mp hu
          linarith
        simp [hu, hcu]
      · have hcu : ¬ c ≤ μ + σ * u := by
          intro h
          apply hu
          rw [div_le_iff₀ hσ]
          linarith
        simp [hu, hcu]
    have h1_eq : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
    have hreal01 : (gaussianReal 0 1).real (Set.Ici z) = 1 - cdf (gaussianReal 0 1) z := by
      have h := gaussianReal_real_Ici 0 one_pos z
      rwa [h1_eq, sub_zero, div_one] at h
    rw [hind, integral_indicator measurableSet_Ici,
      integral_add (integrable_const μ).integrableOn (hint_u.const_mul σ).integrableOn,
      setIntegral_const, smul_eq_mul, integral_const_mul,
      setIntegral_Ici_eq_Ioi_gaussianReal_zero_one z, hreal01]
    ring
  rw [hcond, hsetInt, hprob, invMillsRatio_def]
  have htail : 1 - cdf (gaussianReal 0 1) z ≠ 0 := (one_sub_cdf_gaussianReal_pos z).ne'
  have halg : ∀ t p : ℝ, 1 - t ≠ 0 → (1 - t)⁻¹ * (μ * (1 - t) + σ * p) = μ + σ * (p / (1 - t)) := by
    intro t p ht
    field_simp [ht]
  exact halg (cdf (gaussianReal 0 1) z) (gaussianPDFReal 0 1 z) htail

/-- Conditional expectation `𝔼[X | c ≤ X]` for any random variable `X ~ N(μ, σ²)` (`σ > 0`). -/
theorem condIntegral_id_of_hasLaw_gaussianReal_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (c : ℝ) :
    ∫ ω, X ω ∂(P[|{ω | c ≤ X ω}]) = μ + σ * invMillsRatio ((c - μ) / σ) := by
  have hcond_law : HasLaw X ((gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Ici c])
      (P[|X ⁻¹' Set.Ici c]) := hX.cond measurableSet_Ici
  have hpre : X ⁻¹' Set.Ici c = {ω | c ≤ X ω} := rfl
  rw [← hpre, hcond_law.integral_eq]
  exact condIntegral_gaussianReal_Ici μ hσ c

/-- Conditional expectation `𝔼[X | c ≤ X] = σ * λ(c / σ)` for centered `X ~ N(0, σ²)`
(`σ > 0`). -/
theorem condIntegral_id_of_hasLaw_gaussianReal_zero_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (c : ℝ) :
    ∫ ω, X ω ∂(P[|{ω | c ≤ X ω}]) = σ * invMillsRatio (c / σ) := by
  simpa using condIntegral_id_of_hasLaw_gaussianReal_Ici hσ hX c

/-- Upper-tail conditional expectation of the rectified payoff `max (X ω) 0` given `{c ≤ X}`
for `X ~ N(μ, σ²)` (`σ > 0`): equals `μ + σ * λ((c - μ) / σ)` when `0 ≤ c`, and
`(μ * Φ(μ / σ) + σ * φ(μ / σ)) / (1 - Φ((c - μ) / σ))` when `c < 0`. -/
theorem condIntegral_max_zero_of_hasLaw_gaussianReal_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (c : ℝ) :
    ∫ ω, max (X ω) 0 ∂(P[|{ω | c ≤ X ω}]) =
      if 0 ≤ c then μ + σ * invMillsRatio ((c - μ) / σ)
      else (μ * cdf (gaussianReal 0 1) (μ / σ) + σ * gaussianPDFReal 0 1 (μ / σ)) /
        (1 - cdf (gaussianReal 0 1) ((c - μ) / σ)) := by
  let A : Set Ω := {ω | c ≤ X ω}
  have hA_eq : A = X ⁻¹' Set.Ici c := rfl
  have hcond_law : HasLaw X ((gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Ici c]) (P[|A]) := by
    rw [hA_eq]
    exact hX.cond measurableSet_Ici
  have hcomp : ∫ ω, max (X ω) 0 ∂(P[|A]) =
      ∫ x, max x 0 ∂((gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Ici c]) :=
    hcond_law.integral_comp (by fun_prop : Continuous fun x : ℝ ↦ max x 0).aestronglyMeasurable
  rw [hcomp]
  split_ifs with hc
  · have hae : (fun x : ℝ ↦ max x 0) =ᵐ[(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Ici c]]
        (fun x : ℝ ↦ x) := by
      filter_upwards [ae_cond_mem measurableSet_Ici] with x hx
      exact max_eq_left (hc.trans hx)
    rw [integral_congr_ae hae]
    exact condIntegral_gaussianReal_Ici μ hσ c
  · have hc_neg : c < 0 := lt_of_not_ge hc
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hprob : (gaussianReal μ v).real (Set.Ici c) =
        1 - cdf (gaussianReal 0 1) ((c - μ) / σ) := gaussianReal_real_Ici μ hσ c
    have hcond :
        ∫ x, max x 0 ∂((gaussianReal μ v)[|Set.Ici c]) =
          ((gaussianReal μ v).real (Set.Ici c))⁻¹ *
            ∫ x in Set.Ici c, max x 0 ∂gaussianReal μ v := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def,
        smul_eq_mul]
    have hset : ∫ x in Set.Ici c, max x 0 ∂gaussianReal μ v =
        ∫ x, max x 0 ∂gaussianReal μ v := by
      rw [← integral_indicator measurableSet_Ici]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : c ≤ x
      · simp [hx]
      · have hx_neg : x ≤ 0 := (lt_of_not_ge hx).le.trans hc_neg.le
        simp [hx, max_eq_right hx_neg]
    rw [show (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = v from rfl, hcond, hset, hprob,
      integral_max_zero_gaussianReal μ hσ]
    ring

end ConditionalExpectations

end ProbabilityTheory
