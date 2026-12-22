module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Bochner.CharFun.Inversion

import PaperLib.Probability.LevyProcess.ParametricStable
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Probability.Distributions.Levy.Gaussian
import TauCeti.Probability.Distributions.Levy.Transforms
import TauCeti.Probability.Moments.ComplexMGF

/-!
# Negative Fractional Moments of Differences of Independent Positive Strictly `α`-Stable Variables

Complex Laplace--characteristic analytic continuation, Fourier-inversion bounded densities,
small-ball bounds, negative fractional-moment integrability, and exact positive-part fractional
moments for the difference $Y_1 - Y_2$ of two independent nonnegative strictly $\alpha$-stable
random variables with $\alpha \in (0, 1)$ and Laplace transforms
$\mathbb{E}[e^{-t Y_i}] = e^{-t^\alpha \ell_i}$ ($\ell_i > 0$).

## Main declarations

- `ProbabilityTheory.integrable_cexp_neg_mul`, `ProbabilityTheory.integral_cexp_neg_mul_eq`,
  `ProbabilityTheory.integral_cexp_I_mul_eq`, `ProbabilityTheory.norm_integral_cexp_I_mul_eq`:
  complex Laplace transform on $\{\mathrm{Re}\,z \ge 0\}$, characteristic function, and modulus
  decay.
- `ProbabilityTheory.charFun_map_sub_eq`, `ProbabilityTheory.integrable_charFun_map_sub`,
  `ProbabilityTheory.hasBoundedDensity_map_sub`,
  `ProbabilityTheory.exists_measureReal_abs_sub_le_mul`:
  characteristic function, $L^1$ Fourier inversion, continuous bounded density, and linear
  small-ball bound for $Y_1 - Y_2$.
- `ProbabilityTheory.integrable_abs_sub_rpow`, `ProbabilityTheory.integrable_max_sub_zero_rpow`:
  finiteness of $\mathbb{E}[|Y_1 - Y_2|^p]$ and $\mathbb{E}[(Y_1 - Y_2)_+^p]$ for all
  $p \in (-1, 0)$.
- `ProbabilityTheory.integral_max_sub_zero_rpow`:
  exact fractional moment formula for $\mathbb{E}[(Y_1 - Y_2)_+^p]$ ($p \in (-1, 0)$).
- `ProbabilityTheory.integral_exp_neg_mul_div_sq_gaussianReal`,
  `ProbabilityTheory.indepFun_stableHalf_prod`,
  `ProbabilityTheory.charFunDensity_map_sub_zero_eq`,
  `ProbabilityTheory.not_integrable_abs_sub_rpow_neg_one`,
  `ProbabilityTheory.not_integrable_max_sub_zero_rpow_neg_one`:
  Gaussian $\alpha = 1/2$ non-vacuity witnesses, exact density at zero, and sharpness at $p = -1$.

## References

* Morris Ang, Xin Sun, Pu Yu, Zijie Zhuang, *Boundary touching probability and nested-path
  exponent for non-simple CLE*, arXiv:2401.15904 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### Part 1: Complex Laplace–Characteristic Analytic Continuation -/

section ComplexLaplace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If `Y` is a.e. nonnegative under a finite measure `P` and `0 ≤ z.re`, then
`ω ↦ Complex.exp (-z * (Y ω : ℂ))` is `P`-integrable. -/
theorem integrable_cexp_neg_mul [IsFiniteMeasure P] {Y : Ω → ℝ} (hY_meas : Measurable Y)
    (hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω) {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun ω ↦ Complex.exp (-z * (Y ω : ℂ))) P := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hY_nn] with ω hω
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  nlinarith

/-- Complex Laplace transform continuation on the closed right half-plane `{z : ℂ | 0 ≤ z.re}`:
if `Y ≥ 0` a.e. under a probability measure `P` and `∫ exp (-t * Y) ∂P = exp (-t ^ α * ℓ)` for all
`t > 0` (`α > 0`), then `∫ Complex.exp (-z * Y) ∂P = Complex.exp (-(z ^ (α : ℂ)) * ℓ)` for all
`z : ℂ` with `0 ≤ z.re`. -/
theorem integral_cexp_neg_mul_eq [IsProbabilityMeasure P] {α ℓ : ℝ} (hα : 0 < α)
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hY_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y ω) ∂P = Real.exp (-t ^ α * ℓ))
    {z : ℂ} (hz : 0 ≤ z.re) :
    ∫ ω, Complex.exp (-z * (Y ω : ℂ)) ∂P = Complex.exp (-(z ^ (α : ℂ)) * (ℓ : ℂ)) := by
  let g : ℂ → ℂ := fun w ↦ Complex.exp (-((-w) ^ (α : ℂ)) * (ℓ : ℂ))
  have han : AnalyticOnNhd ℂ g {w : ℂ | w.re < 0} := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_)
      (isOpen_Iio.preimage Complex.continuous_re)
    have hslit : -w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hw))
    exact (((differentiableAt_id.neg.cpow_const hslit).neg.mul_const (ℓ : ℂ)).cexp
      |>.differentiableWithinAt)
  have hsub : Iio (0 : ℝ) ⊆ integrableExpSet Y P := fun t ht ↦ by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hY_nn] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg ht.le hω
  have hmgf : ∀ t ∈ Iio (0 : ℝ), g t = mgf Y P t := fun t ht ↦ by
    have htp : 0 < -t := neg_pos.mpr ht
    have hlap := hY_lap (-t) htp
    simp only [g, mgf, neg_neg] at hlap ⊢
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow htp.le, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp, hlap]
  have hEq : EqOn (complexMGF Y P) g {w : ℂ | w.re < 0} :=
    TauCeti.eqOn_complexMGF_of_eqOn_mgf isOpen_Iio (convex_Iio (0 : ℝ)) hsub han hmgf
  have hcont : ContinuousOn g {w : ℂ | w.re ≤ 0} := fun w hw ↦ by
    have hpow : ContinuousAt (fun u : ℂ ↦ (-u) ^ (α : ℂ)) w :=
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hw))
        (by simpa using hα)).comp continuous_neg.continuousAt
    exact (Complex.continuous_exp.continuousAt.comp
      ((hpow.neg).mul continuousAt_const)).continuousWithinAt
  have hEq_cl : EqOn (complexMGF Y P) g {w : ℂ | w.re ≤ 0} := by
    refine hEq.of_subset_closure (TauCeti.continuousOn_complexMGF_of_nonneg
      hY_meas.aemeasurable hY_nn) hcont (fun _ (h : _ < 0) ↦ le_of_lt h) ?_
    simp only [Complex.closure_setOfPred_re_lt]; exact Subset.rfl
  simpa [complexMGF, g] using hEq_cl (show (-z).re ≤ 0 by simpa using hz)

private lemma cpow_neg_I_mul_ofReal {α : ℝ} (hα : 0 < α) (t : ℝ) :
    (-(Complex.I * (t : ℂ))) ^ (α : ℂ) =
      Complex.exp (-Complex.I * Real.pi * α * (Real.sign t) / 2) * ((|t| ^ α : ℝ) : ℂ) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have habs : 0 < |t| := abs_pos.mpr ht.ne
    have hrew : -(Complex.I * (t : ℂ)) = ((|t| : ℝ) : ℂ) * Complex.I := by
      rw [abs_of_neg ht]; push_cast; ring
    have harg : (((|t| : ℝ) : ℂ)).arg + Complex.I.arg ∈ Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg habs.le, Complex.arg_I, zero_add]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hne : ((|t| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast habs.ne'
    rw [hrew, Complex.cpow_def_of_ne_zero (mul_ne_zero hne Complex.I_ne_zero),
      Complex.log_mul hne Complex.I_ne_zero harg, ← Complex.ofReal_log habs.le, Complex.log_I,
      Real.sign_of_neg ht, Complex.ofReal_cpow habs.le, Complex.cpow_def_of_ne_zero hne,
      ← Complex.ofReal_log habs.le, ← Complex.exp_add]
    congr 1; push_cast; ring
  · simp [Real.zero_rpow hα.ne', Complex.zero_cpow (by exact_mod_cast hα.ne' : (α : ℂ) ≠ 0)]
  · have hrew : -(Complex.I * (t : ℂ)) = ((t : ℝ) : ℂ) * (-Complex.I) := by ring
    have harg : ((t : ℝ) : ℂ).arg + (-Complex.I).arg ∈ Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg ht.le, Complex.arg_neg_I, zero_add]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hne : ((t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [hrew, Complex.cpow_def_of_ne_zero (mul_ne_zero hne (neg_ne_zero.mpr Complex.I_ne_zero)),
      Complex.log_mul hne (neg_ne_zero.mpr Complex.I_ne_zero) harg, ← Complex.ofReal_log ht.le,
      Complex.log_neg_I, Real.sign_of_pos ht, abs_of_pos ht, Complex.ofReal_cpow ht.le,
      Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log ht.le, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- Characteristic function of a nonnegative strictly `α`-stable random variable with Laplace
transform `exp (-t ^ α * ℓ)`. -/
theorem integral_cexp_I_mul_eq [IsProbabilityMeasure P] {α ℓ : ℝ} (hα : 0 < α)
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hY_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y ω) ∂P = Real.exp (-t ^ α * ℓ))
    (t : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (Y ω : ℂ)) ∂P =
      Complex.exp (-Complex.exp (-Complex.I * Real.pi * α * (Real.sign t) / 2) *
        ((|t| ^ α : ℝ) : ℂ) * (ℓ : ℂ)) := by
  have h := integral_cexp_neg_mul_eq hα hY_meas hY_nn hY_lap
    (z := -(Complex.I * (t : ℂ))) (by simp)
  simpa [cpow_neg_I_mul_ofReal hα t, neg_mul] using h

/-- Modulus of the characteristic function of a nonnegative strictly `α`-stable random variable. -/
theorem norm_integral_cexp_I_mul_eq [IsProbabilityMeasure P] {α ℓ : ℝ} (hα : 0 < α)
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hY_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y ω) ∂P = Real.exp (-t ^ α * ℓ))
    (t : ℝ) :
    ‖∫ ω, Complex.exp (Complex.I * (t : ℂ) * (Y ω : ℂ)) ∂P‖ =
      Real.exp (-Real.cos (Real.pi * α / 2) * |t| ^ α * ℓ) := by
  rw [integral_cexp_I_mul_eq hα hY_meas hY_nn hY_lap t, Complex.norm_exp]
  congr 1
  have hexp : Complex.exp (-Complex.I * Real.pi * α * (Real.sign t) / 2) =
      Complex.exp (((-(Real.pi * α * Real.sign t / 2) : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [hexp, neg_mul, neg_mul, Complex.neg_re, mul_assoc, ← Complex.ofReal_mul,
    Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, show Real.pi * α * (-1) / 2 = -(Real.pi * α / 2) by ring,
      Real.cos_neg]; ring
  · simp [Real.zero_rpow hα.ne']
  · rw [Real.sign_of_pos ht, mul_one]; ring

end ComplexLaplace

/-! ### Part 2: Bounded Density, Small-Ball Bound, and Negative Fractional Integrability -/

section DifferenceIntegrability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma charFun_map_sub_factor [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → ℝ}
    (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂) (hindep : IndepFun Y₁ Y₂ P) (t : ℝ) :
    charFun (P.map (fun ω ↦ Y₁ ω - Y₂ ω)) t =
      (∫ ω, Complex.exp (Complex.I * (t : ℂ) * (Y₁ ω : ℂ)) ∂P) *
        (∫ ω, Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (Y₂ ω : ℂ)) ∂P) := by
  have hsub : (fun ω ↦ Y₁ ω - Y₂ ω) = fun ω ↦ Y₁ ω + (-Y₂) ω := by ext ω; simp [sub_eq_add_neg]
  have hindep' : IndepFun Y₁ (-Y₂) P := hindep.comp measurable_id measurable_neg
  rw [hsub, hindep'.charFun_map_fun_add_eq_mul hY₁_meas.aemeasurable hY₂_meas.neg.aemeasurable,
    Pi.mul_apply, charFun_apply_real, charFun_apply_real,
    integral_map hY₁_meas.aemeasurable (by fun_prop),
    integral_map hY₂_meas.neg.aemeasurable (by fun_prop)]
  congr 1
  · congr 1; ext ω; congr 1; ring
  · congr 1; ext ω; congr 1; simp only [Pi.neg_apply]; push_cast; ring

/-- Characteristic function of `Y₁ - Y₂` for independent nonnegative strictly `α`-stable variables
`Y₁, Y₂` with scales `ℓ₁, ℓ₂`. -/
theorem charFun_map_sub_eq [IsProbabilityMeasure P] {α ℓ₁ ℓ₂ : ℝ} (hα : 0 < α)
    {Y₁ Y₂ : Ω → ℝ} (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P, 0 ≤ Y₂ ω)
    (hY₁_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₁ ω) ∂P = Real.exp (-t ^ α * ℓ₁))
    (hY₂_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₂ ω) ∂P = Real.exp (-t ^ α * ℓ₂))
    (hindep : IndepFun Y₁ Y₂ P) (t : ℝ) :
    charFun (P.map (fun ω ↦ Y₁ ω - Y₂ ω)) t =
      Complex.exp (-(Complex.exp (-Complex.I * Real.pi * α * (Real.sign t) / 2) * (ℓ₁ : ℂ) +
        Complex.exp (Complex.I * Real.pi * α * (Real.sign t) / 2) * (ℓ₂ : ℂ)) *
        ((|t| ^ α : ℝ) : ℂ)) := by
  rw [charFun_map_sub_factor hY₁_meas hY₂_meas hindep t,
    integral_cexp_I_mul_eq hα hY₁_meas hY₁_nn hY₁_lap t,
    integral_cexp_I_mul_eq hα hY₂_meas hY₂_nn hY₂_lap (-t), ← Complex.exp_add, abs_neg,
    Real.sign_neg]
  congr 1
  have e2 : -Complex.I * Real.pi * α * (-(Real.sign t) : ℝ) / 2 =
      Complex.I * Real.pi * α * (Real.sign t) / 2 := by push_cast; ring
  rw [e2]; ring

/-- Modulus of the characteristic function of `Y₁ - Y₂`. -/
theorem norm_charFun_map_sub_eq [IsProbabilityMeasure P] {α ℓ₁ ℓ₂ : ℝ} (hα : 0 < α)
    {Y₁ Y₂ : Ω → ℝ} (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P, 0 ≤ Y₂ ω)
    (hY₁_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₁ ω) ∂P = Real.exp (-t ^ α * ℓ₁))
    (hY₂_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₂ ω) ∂P = Real.exp (-t ^ α * ℓ₂))
    (hindep : IndepFun Y₁ Y₂ P) (t : ℝ) :
    ‖charFun (P.map (fun ω ↦ Y₁ ω - Y₂ ω)) t‖ =
      Real.exp (-(Real.cos (Real.pi * α / 2) * (ℓ₁ + ℓ₂)) * |t| ^ α) := by
  rw [charFun_map_sub_factor hY₁_meas hY₂_meas hindep t, norm_mul,
    norm_integral_cexp_I_mul_eq hα hY₁_meas hY₁_nn hY₁_lap t,
    norm_integral_cexp_I_mul_eq hα hY₂_meas hY₂_nn hY₂_lap (-t), abs_neg, ← Real.exp_add]
  congr 1; ring

/-- The characteristic function of `Y₁ - Y₂` is Lebesgue integrable on `ℝ` for `α ∈ (0, 1)` and
`ℓ₁, ℓ₂ > 0`. -/
theorem integrable_charFun_map_sub [IsProbabilityMeasure P] {α ℓ₁ ℓ₂ : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    {Y₁ Y₂ : Ω → ℝ} (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P, 0 ≤ Y₂ ω)
    (hY₁_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₁ ω) ∂P = Real.exp (-t ^ α * ℓ₁))
    (hY₂_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₂ ω) ∂P = Real.exp (-t ^ α * ℓ₂))
    (hindep : IndepFun Y₁ Y₂ P) :
    Integrable (charFun (P.map (fun ω ↦ Y₁ ω - Y₂ ω))) := by
  have hcos : 0 < Real.cos (Real.pi * α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hα.1], by nlinarith [Real.pi_pos, hα.2]⟩
  refine integrable_charFun_of_exp_rpow_decay hα.1 (mul_pos hcos (add_pos hℓ₁ hℓ₂)) le_rfl (C := 1)
    fun t _ ↦ ?_
  rw [one_mul, norm_charFun_map_sub_eq hα.1 hY₁_meas hY₂_meas hY₁_nn hY₂_nn hY₁_lap hY₂_lap
    hindep t]

/-- Fourier inversion gives a continuous bounded probability density for the law of `Y₁ - Y₂`. -/
theorem hasBoundedDensity_map_sub [IsProbabilityMeasure P] {α ℓ₁ ℓ₂ : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    {Y₁ Y₂ : Ω → ℝ} (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P, 0 ≤ Y₂ ω)
    (hY₁_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₁ ω) ∂P = Real.exp (-t ^ α * ℓ₁))
    (hY₂_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₂ ω) ∂P = Real.exp (-t ^ α * ℓ₂))
    (hindep : IndepFun Y₁ Y₂ P) :
    let μ := P.map (fun ω ↦ Y₁ ω - Y₂ ω)
    μ = volume.withDensity (fun x ↦ ENNReal.ofReal (μ.charFunDensity x)) ∧
      Continuous μ.charFunDensity ∧
      ∃ M : ℝ, ∀ x : ℝ, 0 ≤ μ.charFunDensity x ∧ μ.charFunDensity x ≤ M := by
  have hint := integrable_charFun_map_sub hα hℓ₁ hℓ₂ hY₁_meas hY₂_meas hY₁_nn hY₂_nn hY₁_lap hY₂_lap
    hindep
  exact ⟨Measure.eq_withDensity_charFunDensity hint, Measure.continuous_charFunDensity,
    (2 * Real.pi)⁻¹ * ∫ t, ‖charFun (P.map (fun ω ↦ Y₁ ω - Y₂ ω)) t‖,
    fun x ↦ ⟨Measure.charFunDensity_nonneg x, Measure.charFunDensity_le _ x⟩⟩

/-- Linear small-ball probability bound for `Y₁ - Y₂`: there exists `C` such that
`P.real {ω | |Y₁ ω - Y₂ ω| ≤ r} ≤ C * r` for all `r > 0`. -/
theorem exists_measureReal_abs_sub_le_mul [IsProbabilityMeasure P] {α ℓ₁ ℓ₂ : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    {Y₁ Y₂ : Ω → ℝ} (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P, 0 ≤ Y₂ ω)
    (hY₁_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₁ ω) ∂P = Real.exp (-t ^ α * ℓ₁))
    (hY₂_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₂ ω) ∂P = Real.exp (-t ^ α * ℓ₂))
    (hindep : IndepFun Y₁ Y₂ P) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → P.real {ω | |Y₁ ω - Y₂ ω| ≤ r} ≤ C * r := by
  obtain ⟨hμ, _, M, hM⟩ := hasBoundedDensity_map_sub hα hℓ₁ hℓ₂ hY₁_meas hY₂_meas hY₁_nn hY₂_nn
    hY₁_lap hY₂_lap hindep
  have hM0 : 0 ≤ M := (hM 0).1.trans (hM 0).2
  have hsub_meas : Measurable (fun ω ↦ Y₁ ω - Y₂ ω) := hY₁_meas.sub hY₂_meas
  refine ⟨2 * M, fun r hr ↦ ?_⟩
  have hset : {ω | |Y₁ ω - Y₂ ω| ≤ r} = (fun ω ↦ Y₁ ω - Y₂ ω) ⁻¹' Icc (-r) r := by
    ext ω; simp [abs_le]
  rw [hset, Measure.real, ← Measure.map_apply hsub_meas measurableSet_Icc, hμ,
    withDensity_apply _ measurableSet_Icc]
  have hle : ∫⁻ x in Icc (-r) r, ENNReal.ofReal ((P.map (fun ω ↦ Y₁ ω - Y₂ ω)).charFunDensity x) ≤
      ENNReal.ofReal (2 * M * r) := by
    calc ∫⁻ x in Icc (-r) r, ENNReal.ofReal ((P.map (fun ω ↦ Y₁ ω - Y₂ ω)).charFunDensity x)
        ≤ ∫⁻ _ in Icc (-r) r, ENNReal.ofReal M :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hM x).2
      _ = ENNReal.ofReal M * volume (Icc (-r) r) := setLIntegral_const _ _
      _ = ENNReal.ofReal (2 * M * r) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul hM0]; congr 1; ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Negative fractional moment integrability of `|Y₁ - Y₂|` for all `p ∈ (-1, 0)`. -/
theorem integrable_abs_sub_rpow [IsProbabilityMeasure P] {α ℓ₁ ℓ₂ p : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (hp : p ∈ Ioo (-1 : ℝ) 0)
    {Y₁ Y₂ : Ω → ℝ} (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P, 0 ≤ Y₂ ω)
    (hY₁_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₁ ω) ∂P = Real.exp (-t ^ α * ℓ₁))
    (hY₂_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₂ ω) ∂P = Real.exp (-t ^ α * ℓ₂))
    (hindep : IndepFun Y₁ Y₂ P) :
    Integrable (fun ω ↦ |Y₁ ω - Y₂ ω| ^ p) P := by
  obtain ⟨hμ, _, M, hM⟩ := hasBoundedDensity_map_sub hα hℓ₁ hℓ₂ hY₁_meas hY₂_meas hY₁_nn hY₂_nn
    hY₁_lap hY₂_lap hindep
  have hsub_meas : Measurable (fun ω ↦ Y₁ ω - Y₂ ω) := hY₁_meas.sub hY₂_meas
  suffices hμ_int : Integrable (fun x : ℝ ↦ |x| ^ p) (P.map (fun ω ↦ Y₁ ω - Y₂ ω)) from
    hμ_int.comp_measurable hsub_meas
  have hmeas_abs_p : Measurable (fun x : ℝ ↦ |x| ^ p) := by fun_prop
  have hnear : IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Ioo (-1) 1) (P.map (fun ω ↦ Y₁ ω - Y₂ ω)) := by
    have hvol : IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Ioo (-1) 1) volume := by
      have h1 : IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Ioo (0 : ℝ) 1) volume :=
        (((intervalIntegral.intervalIntegrable_rpow' hp.1).1).mono_set Ioo_subset_Ioc_self)
          |>.congr_fun (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioo
      have h2 : IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Ioo (-1 : ℝ) 0) volume := by
        simpa [neg_Ioo, abs_neg] using h1.comp_neg
      have hae : (Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 := by
        have hdiff : Ioo (-1 : ℝ) 1 \ (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1) = {0} := by
          ext x; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, hnot⟩
            push Not at hnot
            rcases lt_or_ge 0 x with hx | hx
            · linarith [hnot.2 hx]
            · linarith [hnot.1 h1]
          · rintro rfl; constructor <;> norm_num
        refine ae_eq_set.mpr ⟨by rw [hdiff]; simp,
          measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := volume))⟩
        exfalso; rcases hx.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hx.2 ⟨by linarith, by linarith⟩
      exact (h2.union h1).congr_set_ae hae
    refine ⟨hmeas_abs_p.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, hμ, restrict_withDensity measurableSet_Ioo,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    calc ∫⁻ x in Ioo (-1) 1,
          ENNReal.ofReal ((P.map (fun ω ↦ Y₁ ω - Y₂ ω)).charFunDensity x) * ‖|x| ^ p‖ₑ
        ≤ ∫⁻ x in Ioo (-1) 1, ENNReal.ofReal M * ‖|x| ^ p‖ₑ :=
          lintegral_mono fun x ↦ by gcongr; exact (hM x).2
      _ = ENNReal.ofReal M * ∫⁻ x in Ioo (-1) 1, ‖|x| ^ p‖ₑ :=
          lintegral_const_mul _ (by fun_prop)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol.hasFiniteIntegral
  have hfar : IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Ioo (-1) 1)ᶜ (P.map (fun ω ↦ Y₁ ω - Y₂ ω)) := by
    refine Integrable.of_bound hmeas_abs_p.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with x hx
    have hge : 1 ≤ |x| := by
      rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rcases hx with hle | hge
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
    exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hge hp.2.le).trans_eq (Real.one_rpow p)
  rw [← integrableOn_univ, ← union_compl_self (Ioo (-1 : ℝ) 1)]
  exact hnear.union hfar

/-- Negative fractional moment integrability of `(max (Y₁ - Y₂) 0) ^ p` for all `p ∈ (-1, 0)`. -/
theorem integrable_max_sub_zero_rpow [IsProbabilityMeasure P] {α ℓ₁ ℓ₂ p : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (hp : p ∈ Ioo (-1 : ℝ) 0)
    {Y₁ Y₂ : Ω → ℝ} (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P, 0 ≤ Y₂ ω)
    (hY₁_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₁ ω) ∂P = Real.exp (-t ^ α * ℓ₁))
    (hY₂_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₂ ω) ∂P = Real.exp (-t ^ α * ℓ₂))
    (hindep : IndepFun Y₁ Y₂ P) :
    Integrable (fun ω ↦ (max (Y₁ ω - Y₂ ω) 0) ^ p) P := by
  have hmeas : Measurable (fun ω ↦ (max (Y₁ ω - Y₂ ω) 0) ^ p) := by fun_prop
  refine (integrable_abs_sub_rpow hα hℓ₁ hℓ₂ hp hY₁_meas hY₂_meas hY₁_nn hY₂_nn hY₁_lap hY₂_lap
    hindep).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) p)]
  rcases le_or_gt (Y₁ ω - Y₂ ω) 0 with h | h
  · rw [max_eq_right h, Real.zero_rpow hp.2.ne]; exact Real.rpow_nonneg (abs_nonneg _) p
  · rw [max_eq_left h.le, abs_of_pos h]

end DifferenceIntegrability

/-! ### Part 3: Complex Gamma / Oscillatory Integrals and Exact Fractional Moment Formula -/

section ComplexGammaAndMoment

private lemma norm_rpow_mul_cexp_neg {u s : ℝ} (hu : 0 ≤ u) (z : ℂ) :
    ‖((u ^ s : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))‖ = u ^ s * Real.exp (-z.re * u) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu _), Complex.norm_exp]
  simp [neg_mul]

/-- Complex power-exponential Gamma integral: for `α > 0`, `b > 0`, and `w : ℂ` with `0 < w.re`,
`∫ u in Ioi 0, (u ^ (b - 1) : ℂ) * Complex.exp (-w * (u ^ α : ℂ)) = (Γ(b / α) / α) * w ^ (-b / α)`.
-/
theorem integral_Ioi_rpow_mul_cexp_neg_mul_rpow {α b : ℝ} (hα : 0 < α) (hb : 0 < b)
    {w : ℂ} (hw : 0 < w.re) :
    ∫ u in Ioi (0 : ℝ), ((u ^ (b - 1) : ℝ) : ℂ) * Complex.exp (-w * ((u ^ α : ℝ) : ℂ)) =
      ((Real.Gamma (b / α) / α : ℝ) : ℂ) * w ^ ((-(b / α) : ℝ) : ℂ) := by
  have hsub := integral_comp_rpow_Ioi
    (fun u : ℝ ↦ ((u ^ (b - 1) : ℝ) : ℂ) * Complex.exp (-w * ((u ^ α : ℝ) : ℂ)))
    (p := α⁻¹) (inv_ne_zero hα.ne')
  rw [← hsub, abs_of_pos (inv_pos.mpr hα)]
  have hcongr : ∫ v in Ioi (0 : ℝ),
      (α⁻¹ * v ^ (α⁻¹ - 1)) •
        ((((v ^ α⁻¹) ^ (b - 1) : ℝ) : ℂ) * Complex.exp (-w * (((v ^ α⁻¹) ^ α : ℝ) : ℂ))) =
      ((α⁻¹ : ℝ) : ℂ) * ∫ v in Ioi (0 : ℝ),
        (v : ℂ) ^ (((b / α : ℝ) : ℂ) - 1) * Complex.exp (-(w * (v : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    have hvα : (v ^ α⁻¹) ^ α = v := by
      rw [← Real.rpow_mul hv.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    rw [Complex.real_smul, hvα, ← Real.rpow_mul hv.le, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hv.le, neg_mul]
    push_cast; rw [← mul_assoc, ← mul_assoc]; congr 1
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hv]
    congr 2
    rw [div_eq_mul_inv]; ring_nf
  rw [hcongr, Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos (by simpa using div_pos hb hα) hw,
    Complex.Gamma_ofReal, ← Complex.ofReal_neg, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_eq_div]

private lemma ibp_rpow_mul_cexp_Icc {a R : ℝ} {w : ℂ} (hw : w ≠ 0) (hR : 1 ≤ R) :
    ∫ v in (1 : ℝ)..R, ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ)) =
      -(((R ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (R : ℂ)) / w) +
        Complex.exp (-w) / w +
        (((a - 1 : ℝ) : ℂ) / w) *
          ∫ v in (1 : ℝ)..R, ((v ^ (a - 2) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ)) := by
  have hu_pos : ∀ v ∈ uIcc (1 : ℝ) R, 0 < v := fun v hv ↦ by
    rw [uIcc_of_le hR] at hv; linarith [hv.1]
  have hu : ∀ v ∈ uIcc (1 : ℝ) R, HasDerivAt (fun x : ℝ ↦ ((x ^ (a - 1) : ℝ) : ℂ))
      ((((a - 1) * v ^ (a - 2) : ℝ) : ℂ)) v := fun v hv ↦ by
    have h1 := (Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl (hu_pos v hv).ne')).ofReal_comp
    simpa only [show a - 1 - 1 = a - 2 by ring] using h1
  have hv : ∀ v ∈ uIcc (1 : ℝ) R, HasDerivAt (fun x : ℝ ↦ -(Complex.exp (-w * (x : ℂ)) / w))
      (Complex.exp (-w * (v : ℂ))) v := fun v _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -w * (x : ℂ)) (-w) v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (-w)
    convert ((h1.cexp).div_const w).neg using 1; field_simp [hw]
  have hu' : IntervalIntegrable (fun v : ℝ ↦ ((((a - 1) * v ^ (a - 2) : ℝ) : ℂ))) volume 1 R :=
    ContinuousOn.intervalIntegrable fun v hv ↦ ContinuousAt.continuousWithinAt
      (Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_rpow_const v (a - 2) (Or.inl (hu_pos v hv).ne')).const_mul (a - 1)))
  have hv' : IntervalIntegrable (fun v : ℝ ↦ Complex.exp (-w * (v : ℂ))) volume 1 R :=
    (by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (-w * (v : ℂ))).intervalIntegrable 1 R
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv', Real.one_rpow,
    Complex.ofReal_one, one_mul, mul_one]
  have hint_eq : ∫ v in (1 : ℝ)..R,
        (((a - 1) * v ^ (a - 2) : ℝ) : ℂ) * -(Complex.exp (-w * (v : ℂ)) / w) =
      -((((a - 1 : ℝ) : ℂ) / w) *
        ∫ v in (1 : ℝ)..R, ((v ^ (a - 2) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun v _ ↦ by push_cast; ring
  rw [hint_eq]; ring

private lemma integrableOn_rpow_mul_cexp_Ioc_one {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 ≤ w.re) :
    IntegrableOn (fun v : ℝ ↦ ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ)))
      (Ioc (0 : ℝ) 1) volume := by
  have hdom : IntegrableOn (fun v : ℝ ↦ v ^ (a - 1)) (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
  refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [norm_rpow_mul_cexp_neg hv.1.le]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hv.1]))
    (Real.rpow_nonneg hv.1.le _)).trans_eq (mul_one _)

private lemma integrableOn_rpow_sub_two_cexp_Ioi {a : ℝ} (ha : a < 1) {w : ℂ} (hw : 0 ≤ w.re) :
    IntegrableOn (fun v : ℝ ↦ ((v ^ (a - 2) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ)))
      (Ioi (1 : ℝ)) volume := by
  have hdom : IntegrableOn (fun v : ℝ ↦ v ^ (a - 2)) (Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 1 < v)
  rw [norm_rpow_mul_cexp_neg (by linarith)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
    (Real.rpow_nonneg (by linarith) _)).trans_eq (mul_one _)

private lemma integrableOn_rpow_mul_cexp_Ioc_ge_one {a R : ℝ} (w : ℂ) :
    IntegrableOn (fun v : ℝ ↦ ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ)))
      (Ioc (1 : ℝ) R) volume := by
  refine (ContinuousOn.integrableOn_Icc fun v hv ↦ ContinuousAt.continuousWithinAt ?_).mono_set
    Ioc_subset_Icc_self
  have hpos : (0 : ℝ) < v := by linarith [hv.1]
  exact (Complex.continuous_ofReal.continuousAt.comp
    (Real.continuousAt_rpow_const v (a - 1) (Or.inl hpos.ne'))).mul
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-w * (x : ℂ))).continuousAt

private lemma norm_integral_Ioc_rpow_mul_cexp_le {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (R : ℝ) (hR : 0 ≤ R) :
    ‖∫ v in Ioc (0 : ℝ) R, ((v ^ (a - 1) : ℝ) : ℂ) *
        Complex.exp (-((s : ℝ) * Complex.I) * (v : ℂ))‖ ≤ 1 / a + 3 := by
  let w : ℂ := (s : ℂ) * Complex.I
  have hw_ne : w ≠ 0 := by rcases hs with rfl | rfl <;> simp [w]
  have hw_re : w.re = 0 := by simp [w]
  have hw_norm : ‖w‖ = 1 := by
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    simp [w, hs_abs]
  have hsmall (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
      ‖∫ v in Ioc (0 : ℝ) b, ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ))‖ ≤ 1 / a := by
    calc ‖∫ v in Ioc (0 : ℝ) b, ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ))‖
        ≤ ∫ v in Ioc (0 : ℝ) b, ‖((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ v in Ioc (0 : ℝ) b, v ^ (a - 1) := setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
          rw [norm_rpow_mul_cexp_neg hv.1.le, hw_re, neg_zero, zero_mul, Real.exp_zero, mul_one]
      _ = b ^ a / a := by
          rw [← intervalIntegral.integral_of_le hb0, integral_rpow (Or.inl (by linarith [ha.1])),
            sub_add_cancel, Real.zero_rpow ha.1.ne', sub_zero]
      _ ≤ 1 / a := div_le_div_of_nonneg_right (Real.rpow_le_one hb0 hb1 ha.1.le) ha.1.le
  rcases le_or_gt R 1 with hR1 | hR1
  · exact (hsmall R hR hR1).trans (by linarith)
  · have hsplit : ∫ v in Ioc (0 : ℝ) R, ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ)) =
        (∫ v in Ioc (0 : ℝ) 1, ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ))) +
        ∫ v in (1 : ℝ)..R, ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ)) := by
      rw [intervalIntegral.integral_of_le hR1.le,
        ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (integrableOn_rpow_mul_cexp_Ioc_one ha.1 hw_re.ge)
          (integrableOn_rpow_mul_cexp_Ioc_ge_one w),
        Ioc_union_Ioc_eq_Ioc zero_le_one hR1.le]
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add (hsmall 1 zero_le_one le_rfl) ?_)
    rw [ibp_rpow_mul_cexp_Icc hw_ne hR1.le]
    set t1 := -(((R ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (R : ℂ)) / w)
    set t2 := Complex.exp (-w) / w
    set t3 := (((a - 1 : ℝ) : ℂ) / w) *
      ∫ v in (1 : ℝ)..R, ((v ^ (a - 2) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ))
    have ht1 : ‖t1‖ ≤ 1 := by
      simp only [t1, norm_neg, norm_div, norm_rpow_mul_cexp_neg (by linarith : (0 : ℝ) ≤ R),
        hw_re, neg_zero, zero_mul, Real.exp_zero, mul_one, hw_norm, div_one]
      exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hR1.le (by linarith [ha.2])).trans_eq
        (Real.one_rpow _)
    have ht2 : ‖t2‖ = 1 := by simp [t2, Complex.norm_exp, hw_re, hw_norm]
    have ht3 : ‖t3‖ ≤ 1 := by
      simp only [t3, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        hw_norm, div_one, intervalIntegral.integral_of_le hR1.le]
      rw [abs_of_neg (by linarith [ha.2])]
      have hle_int : ‖∫ v in Ioc (1 : ℝ) R, ((v ^ (a - 2) : ℝ) : ℂ) *
            Complex.exp (-w * (v : ℂ))‖ ≤ (1 - R ^ (a - 1)) / (1 - a) := by
        calc ‖∫ v in Ioc (1 : ℝ) R, ((v ^ (a - 2) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ))‖
            ≤ ∫ v in Ioc (1 : ℝ) R, ‖((v ^ (a - 2) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ))‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ v in Ioc (1 : ℝ) R, v ^ (a - 2) := setIntegral_congr_fun measurableSet_Ioc
              fun v hv ↦ by
                rw [norm_rpow_mul_cexp_neg (by linarith [hv.1]), hw_re, neg_zero, zero_mul,
                  Real.exp_zero, mul_one]
          _ = (R ^ (a - 1) - 1) / (a - 1) := by
              rw [← intervalIntegral.integral_of_le hR1.le,
                integral_rpow (Or.inr ⟨by linarith [ha.2],
                  notMem_uIcc_of_lt zero_lt_one (by linarith)⟩),
                show a - 2 + 1 = a - 1 by ring, Real.one_rpow]
          _ = (1 - R ^ (a - 1)) / (1 - a) := by
              rw [show a - 1 = -(1 - a) by ring, div_neg]; ring
      have h1a : -(a - 1) = 1 - a := by ring
      rw [h1a]
      calc (1 - a) * ‖∫ v in Ioc (1 : ℝ) R, ((v ^ (a - 2) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ))‖
          ≤ (1 - a) * ((1 - R ^ (a - 1)) / (1 - a)) :=
            mul_le_mul_of_nonneg_left hle_int (by linarith [ha.2])
        _ = 1 - R ^ (a - 1) := mul_div_cancel₀ _ (by linarith [ha.2])
        _ ≤ 1 := by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ R) (a - 1)]
    linarith [norm_add_le (t1 + t2) t3, norm_add_le t1 t2]

private lemma gamma_ibp_eps {a ε : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    (Real.Gamma a : ℂ) * ((ε : ℂ) + Complex.I) ^ ((-a : ℝ) : ℂ) =
      (∫ v in Ioc (0 : ℝ) 1, ((v ^ (a - 1) : ℝ) : ℂ) *
          Complex.exp (-((ε : ℂ) + Complex.I) * (v : ℂ))) +
      Complex.exp (-((ε : ℂ) + Complex.I)) / ((ε : ℂ) + Complex.I) +
      (((a - 1 : ℝ) : ℂ) / ((ε : ℂ) + Complex.I)) *
        ∫ v in Ioi (1 : ℝ), ((v ^ (a - 2) : ℝ) : ℂ) *
          Complex.exp (-((ε : ℂ) + Complex.I) * (v : ℂ)) := by
  let w : ℂ := (ε : ℂ) + Complex.I
  have hw_re : 0 < w.re := by simp [w, hε]
  have hw_ne : w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [w] at this; linarith
  have hGamma : (Real.Gamma a : ℂ) * w ^ ((-a : ℝ) : ℂ) =
      ∫ v in Ioi (0 : ℝ), ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ)) := by
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos (s := (a : ℂ)) (z := w)
      (by simpa using ha.1) hw_re
    rw [Complex.Gamma_ofReal, ← Complex.ofReal_neg] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hv.le, neg_mul]
  rw [hGamma]
  have hint_full : IntegrableOn (fun v : ℝ ↦ ((v ^ (a - 1) : ℝ) : ℂ) *
      Complex.exp (-w * (v : ℂ))) (Ioi (0 : ℝ)) volume := by
    have hr : IntegrableOn (fun v : ℝ ↦ v ^ (a - 1) * Real.exp (-ε * v)) (Ioi (0 : ℝ)) volume := by
      simpa [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith [ha.1])
        one_pos hε
    refine hr.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [norm_rpow_mul_cexp_neg hv.le]; simp [w]
  rw [← Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi zero_le_one)),
    add_assoc]
  congr 1
  have hlim1 := intervalIntegral_tendsto_integral_Ioi 1
    (hint_full.mono_set (Ioi_subset_Ioi zero_le_one)) tendsto_id
  have htail : Tendsto (fun R : ℝ ↦ -(((R ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (R : ℂ)) / w))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm'
      (a := fun R : ℝ ↦ R ^ (a - 1) / ‖w‖) ?_ ?_)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_neg, norm_div,
        norm_rpow_mul_cexp_neg (by linarith)]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
        (Real.rpow_nonneg (by linarith) _)).trans_eq (mul_one _)
    · simpa using (tendsto_rpow_neg_atTop (by linarith [ha.2] : 0 < -(a - 1))).div_const ‖w‖
  have hlim2 := (htail.add (tendsto_const_nhds (x := Complex.exp (-w) / w))).add
    ((intervalIntegral_tendsto_integral_Ioi 1
      (integrableOn_rpow_sub_two_cexp_Ioi ha.2 hw_re.le) tendsto_id).const_mul
      (((a - 1 : ℝ) : ℂ) / w))
  have hev : ∀ᶠ R : ℝ in atTop,
      ∫ v in (1 : ℝ)..R, ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ)) =
        -(((R ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (R : ℂ)) / w) + Complex.exp (-w) / w +
          (((a - 1 : ℝ) : ℂ) / w) *
            ∫ v in (1 : ℝ)..R, ((v ^ (a - 2) : ℝ) : ℂ) * Complex.exp (-w * (v : ℂ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR using ibp_rpow_mul_cexp_Icc hw_ne hR
  simpa only [zero_add] using tendsto_nhds_unique (hlim1.congr' hev) hlim2

/-- Improper oscillatory Gamma integral: for `a ∈ (0, 1)`,
`∫ v in Ioc 0 R, (v ^ (a - 1) : ℂ) * Complex.exp (-Complex.I * v) → Γ(a) * exp (-i π a / 2)`
as `R → ∞`. -/
theorem tendsto_integral_Ioc_rpow_mul_cexp_neg_I_mul {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun R : ℝ ↦ ∫ v in Ioc (0 : ℝ) R,
        ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (v : ℂ)))
      atTop (𝓝 ((Real.Gamma a : ℂ) * Complex.exp (-Complex.I * Real.pi * a / 2))) := by
  have harg_tend : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 Complex.I) := by
    simpa using ((Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).add
      (tendsto_const_nhds (x := Complex.I))
  have hGamma_zero :
      (Real.Gamma a : ℂ) * Complex.exp (-Complex.I * Real.pi * a / 2) =
        (∫ v in Ioc (0 : ℝ) 1, ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (v : ℂ))) +
        Complex.exp (-Complex.I) / Complex.I +
        (((a - 1 : ℝ) : ℂ) / Complex.I) *
          ∫ v in Ioi (1 : ℝ), ((v ^ (a - 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (v : ℂ)) := by
    have hI_cpow : Complex.I ^ ((-a : ℝ) : ℂ) = Complex.exp (-Complex.I * Real.pi * a / 2) := by
      rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]; congr 1; push_cast; ring
    have hlhs : Tendsto (fun ε : ℝ ↦ (Real.Gamma a : ℂ) * ((ε : ℂ) + Complex.I) ^ ((-a : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((Real.Gamma a : ℂ) * Complex.exp (-Complex.I * Real.pi * a / 2))) := by
      rw [← hI_cpow]
      exact ((continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp)))).tendsto
        |>.comp harg_tend).const_mul _
    have hrhs1 : Tendsto (fun ε : ℝ ↦ ∫ v in Ioc (0 : ℝ) 1,
        ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-((ε : ℂ) + Complex.I) * (v : ℂ))) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ v in Ioc (0 : ℝ) 1,
          ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (v : ℂ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ v ^ (a - 1))
        (.of_forall fun _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable) ?_
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [ha.1])).1 (ae_of_all _ fun v ↦ ?_)
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        rw [norm_rpow_mul_cexp_neg hv.1.le]; simp only [add_re, ofReal_re, I_re, add_zero]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hv.1]))
          (Real.rpow_nonneg hv.1.le _)).trans_eq (mul_one _)
      · have hc : Continuous fun ε : ℝ ↦ ((v ^ (a - 1) : ℝ) : ℂ) *
            Complex.exp (-((ε : ℂ) + Complex.I) * (v : ℂ)) := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hrhs2 : Tendsto (fun ε : ℝ ↦ Complex.exp (-((ε : ℂ) + Complex.I)) / ((ε : ℂ) + Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (-Complex.I) / Complex.I)) :=
      ((Complex.continuous_exp.tendsto _).comp harg_tend.neg).div harg_tend Complex.I_ne_zero
    have hrhs3 : Tendsto (fun ε : ℝ ↦ (((a - 1 : ℝ) : ℂ) / ((ε : ℂ) + Complex.I)) *
          ∫ v in Ioi (1 : ℝ), ((v ^ (a - 2) : ℝ) : ℂ) *
            Complex.exp (-((ε : ℂ) + Complex.I) * (v : ℂ))) (𝓝[>] (0 : ℝ))
        (𝓝 ((((a - 1 : ℝ) : ℂ) / Complex.I) *
          ∫ v in Ioi (1 : ℝ), ((v ^ (a - 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (v : ℂ)))) := by
      refine (tendsto_const_nhds.div harg_tend Complex.I_ne_zero).mul
        (tendsto_integral_filter_of_dominated_convergence (fun v ↦ v ^ (a - 2))
          (.of_forall fun _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable) ?_
          (integrableOn_Ioi_rpow_of_lt (by linarith [ha.2]) zero_lt_one) (ae_of_all _ fun v ↦ ?_))
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 1 < v)
        rw [norm_rpow_mul_cexp_neg (by linarith)]; simp only [add_re, ofReal_re, I_re, add_zero]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
          (Real.rpow_nonneg (by linarith) _)).trans_eq (mul_one _)
      · have hc : Continuous fun ε : ℝ ↦ ((v ^ (a - 2) : ℝ) : ℂ) *
            Complex.exp (-((ε : ℂ) + Complex.I) * (v : ℂ)) := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hlhs.congr' ?_) ((hrhs1.add hrhs2).add hrhs3)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact gamma_ibp_eps ha hε
  rw [hGamma_zero]
  have htail : Tendsto (fun R : ℝ ↦
      -(((R ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (R : ℂ)) / Complex.I)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' (a := fun R : ℝ ↦ R ^ (a - 1))
      ?_ (by simpa using tendsto_rpow_neg_atTop (by linarith [ha.2] : 0 < -(a - 1))))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_neg, norm_div,
      norm_rpow_mul_cexp_neg (by linarith)]
    simp
  have hlim_rhs := (tendsto_const_nhds (x := ∫ v in Ioc (0 : ℝ) 1,
      ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (v : ℂ)))).add ((htail.add
      (tendsto_const_nhds (x := Complex.exp (-Complex.I) / Complex.I))).add
    ((intervalIntegral_tendsto_integral_Ioi 1
      (integrableOn_rpow_sub_two_cexp_Ioi ha.2 (w := Complex.I) (by simp)) tendsto_id).const_mul
      (((a - 1 : ℝ) : ℂ) / Complex.I)))
  have hev : ∀ᶠ R : ℝ in atTop,
      (∫ v in Ioc (0 : ℝ) 1, ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (v : ℂ))) +
      (-(((R ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (R : ℂ)) / Complex.I) +
        Complex.exp (-Complex.I) / Complex.I +
        (((a - 1 : ℝ) : ℂ) / Complex.I) *
          ∫ v in (1 : ℝ)..R, ((v ^ (a - 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (v : ℂ))) =
      ∫ v in Ioc (0 : ℝ) R, ((v ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (v : ℂ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [← ibp_rpow_mul_cexp_Icc Complex.I_ne_zero hR, intervalIntegral.integral_of_le hR,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_rpow_mul_cexp_Ioc_one ha.1 (w := Complex.I) (by simp))
        (integrableOn_rpow_mul_cexp_Ioc_ge_one Complex.I),
      Ioc_union_Ioc_eq_Ioc zero_le_one hR]
  simpa only [zero_add, add_assoc] using hlim_rhs.congr' hev

private lemma change_var_oscillatory {a N x : ℝ} (hN : 0 ≤ N) (hx : x ≠ 0) :
    ∫ u in Ioc (0 : ℝ) N, ((u ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) =
      ((|x| ^ (-a) : ℝ) : ℂ) *
        ∫ v in Ioc (0 : ℝ) (N * |x|), ((v ^ (a - 1) : ℝ) : ℂ) *
          Complex.exp (-((Real.sign x : ℂ) * Complex.I) * (v : ℂ)) := by
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := N) (c := |x|)
    (f := fun v : ℝ ↦ ((v ^ (a - 1) : ℝ) : ℂ) *
      Complex.exp (-((Real.sign x : ℂ) * Complex.I) * (v : ℂ))) hxpos.ne'
  rw [mul_zero, mul_comm |x| N, intervalIntegral.integral_of_le hN,
    intervalIntegral.integral_of_le (mul_nonneg hN hxpos.le)] at hsub
  have hscale : ∫ u in Ioc (0 : ℝ) N, ((u ^ (a - 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) =
      ((|x| ^ (1 - a) : ℝ) : ℂ) * ∫ u in Ioc (0 : ℝ) N,
        (((|x| * u) ^ (a - 1) : ℝ) : ℂ) *
          Complex.exp (-((Real.sign x : ℂ) * Complex.I) * ((|x| * u : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hpow : |x| ^ (1 - a) * |x| ^ (a - 1) = 1 := by
      rw [← Real.rpow_add hxpos]; ring_nf; exact Real.rpow_zero _
    have hsgn : Real.sign x * |x| = x := by
      rcases hx.lt_or_gt with h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    have hexp_eq : -((Real.sign x : ℂ) * Complex.I) * ((|x| * u : ℝ) : ℂ) =
        -Complex.I * (u : ℂ) * (x : ℂ) := by
      calc -((Real.sign x : ℂ) * Complex.I) * ((|x| * u : ℝ) : ℂ)
          = -Complex.I * (u : ℂ) * ((Real.sign x * |x| : ℝ) : ℂ) := by push_cast; ring
        _ = -Complex.I * (u : ℂ) * (x : ℂ) := by rw [hsgn]
    rw [Real.mul_rpow hxpos.le hu.1.le, hexp_eq, Complex.ofReal_mul, ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, hpow, Complex.ofReal_one, one_mul]
  rw [hscale, hsub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2; rw [← Real.rpow_neg_one, ← Real.rpow_add hxpos]; congr 1; ring

private lemma norm_oscillatory_le {p N x : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 0) (hN : 0 ≤ N)
    (hx : x ≠ 0) :
    ‖∫ u in Ioc (0 : ℝ) N, ((u ^ (-p - 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ))‖ ≤ (1 / (-p) + 3) * |x| ^ p := by
  have ha : -p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hs : Real.sign x = 1 ∨ Real.sign x = -1 := by
    rcases hx.lt_or_gt with h | h
    · exact Or.inr (Real.sign_of_neg h)
    · exact Or.inl (Real.sign_of_pos h)
  rw [change_var_oscillatory (a := -p) hN hx, neg_neg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_integral_Ioc_rpow_mul_cexp_le ha hs (N * |x|) (mul_nonneg hN (abs_nonneg x)))
    (Real.rpow_nonneg (abs_nonneg x) p)

private lemma tendsto_re_oscillatory {p x : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 0) (hx : x ≠ 0) :
    Tendsto (fun N : ℝ ↦ (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
        ∫ u in Ioc (0 : ℝ) N, ((u ^ (-p - 1) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ))).re)
      atTop (𝓝 ((Real.pi / Real.Gamma (p + 1)) * (max x 0) ^ p)) := by
  have ha : -p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hbase := (tendsto_integral_Ioc_rpow_mul_cexp_neg_I_mul ha).comp
    (tendsto_id.atTop_mul_const (abs_pos.mpr hx))
  rcases hx.lt_or_gt with hneg | hpos
  · have hconj : Tendsto (fun N : ℝ ↦ ∫ v in Ioc (0 : ℝ) (N * |x|),
        ((v ^ (-p - 1) : ℝ) : ℂ) * Complex.exp (-((Real.sign x : ℂ) * Complex.I) * (v : ℂ)))
        atTop (𝓝 ((Real.Gamma (-p) : ℂ) *
          Complex.exp (Complex.I * Real.pi * ((-p : ℝ) : ℂ) / 2))) := by
      have h1 := (Complex.continuous_conj.tendsto _).comp hbase
      have htarget : starRingEnd ℂ ((Real.Gamma (-p) : ℂ) *
            Complex.exp (-Complex.I * Real.pi * ((-p : ℝ) : ℂ) / 2)) =
          (Real.Gamma (-p) : ℂ) * Complex.exp (Complex.I * Real.pi * ((-p : ℝ) : ℂ) / 2) := by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 2; simp [map_div₀, map_mul, map_ofNat]
      rw [htarget] at h1
      refine h1.congr fun N ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Real.sign_of_neg hneg]
      congr 2; simp [map_mul]
    have hfull := (Complex.continuous_re.tendsto _).comp
      ((hconj.const_mul ((|x| ^ p : ℝ) : ℂ)).const_mul
        (Complex.exp (Complex.I * Real.pi * (p + 1) / 2)))
    have heval : (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
        (((|x| ^ p : ℝ) : ℂ) * ((Real.Gamma (-p) : ℂ) *
          Complex.exp (Complex.I * Real.pi * ((-p : ℝ) : ℂ) / 2)))).re =
        (Real.pi / Real.Gamma (p + 1)) * (max x 0) ^ p := by
      rw [max_eq_right hneg.le, Real.zero_rpow hp.2.ne, mul_zero]
      have hprod : Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
            (((|x| ^ p : ℝ) : ℂ) * ((Real.Gamma (-p) : ℂ) *
              Complex.exp (Complex.I * Real.pi * ((-p : ℝ) : ℂ) / 2))) =
          (((|x| ^ p * Real.Gamma (-p) : ℝ) : ℂ)) *
            Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) := by
        rw [Complex.ofReal_mul]
        calc _ = ((|x| ^ p : ℝ) : ℂ) * (Real.Gamma (-p) : ℂ) *
                (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
                  Complex.exp (Complex.I * Real.pi * ((-p : ℝ) : ℂ) / 2)) := by ring
          _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
      rw [hprod, Complex.exp_pi_div_two_mul_I]; simp
    rw [heval] at hfull
    refine hfull.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
    dsimp only [Function.comp_apply]
    rw [change_var_oscillatory (a := -p) hN hx, neg_neg]
  · have hpos_lim : Tendsto (fun N : ℝ ↦ ∫ v in Ioc (0 : ℝ) (N * |x|),
        ((v ^ (-p - 1) : ℝ) : ℂ) * Complex.exp (-((Real.sign x : ℂ) * Complex.I) * (v : ℂ)))
        atTop (𝓝 ((Real.Gamma (-p) : ℂ) *
          Complex.exp (-Complex.I * Real.pi * ((-p : ℝ) : ℂ) / 2))) :=
      hbase.congr fun N ↦ setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by
        rw [Real.sign_of_pos hpos]; simp
    have hfull := (Complex.continuous_re.tendsto _).comp
      ((hpos_lim.const_mul ((|x| ^ p : ℝ) : ℂ)).const_mul
        (Complex.exp (Complex.I * Real.pi * (p + 1) / 2)))
    have heval : (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
        (((|x| ^ p : ℝ) : ℂ) * ((Real.Gamma (-p) : ℂ) *
          Complex.exp (-Complex.I * Real.pi * ((-p : ℝ) : ℂ) / 2)))).re =
        (Real.pi / Real.Gamma (p + 1)) * (max x 0) ^ p := by
      rw [max_eq_left hpos.le, abs_of_pos hpos]
      have hprod : Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
            (((x ^ p : ℝ) : ℂ) * ((Real.Gamma (-p) : ℂ) *
              Complex.exp (-Complex.I * Real.pi * ((-p : ℝ) : ℂ) / 2))) =
          (((x ^ p * Real.Gamma (-p) : ℝ) : ℂ)) *
            Complex.exp (((Real.pi * p + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_mul]
        calc _ = ((x ^ p : ℝ) : ℂ) * (Real.Gamma (-p) : ℂ) *
                (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
                  Complex.exp (-Complex.I * Real.pi * ((-p : ℝ) : ℂ) / 2)) := by ring
          _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
      rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_add_pi_div_two]
      have hrefl := Real.Gamma_mul_Gamma_one_sub (-p)
      rw [show 1 - -p = p + 1 by ring, mul_neg, Real.sin_neg] at hrefl
      have hGp1 : Real.Gamma (p + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hp.1])).ne'
      have hsin : Real.sin (Real.pi * p) ≠ 0 := by
        have hpos_sin : 0 < Real.sin (Real.pi * (-p)) :=
          Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hp.2])
            (by nlinarith [Real.pi_pos, hp.1])
        rw [mul_neg, Real.sin_neg] at hpos_sin; linarith
      have hgs : Real.Gamma (-p) * (-Real.sin (Real.pi * p)) = Real.pi / Real.Gamma (p + 1) := by
        have h1 : Real.Gamma (-p) * Real.Gamma (p + 1) * (-Real.sin (Real.pi * p)) = Real.pi := by
          rw [hrefl, div_neg, neg_mul_neg, div_mul_cancel₀ _ hsin]
        rw [eq_div_iff hGp1]; linarith
      calc x ^ p * Real.Gamma (-p) * -Real.sin (Real.pi * p)
          = (Real.Gamma (-p) * (-Real.sin (Real.pi * p))) * x ^ p := by ring
        _ = Real.pi / Real.Gamma (p + 1) * x ^ p := by rw [hgs]
    rw [heval] at hfull
    refine hfull.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
    dsimp only [Function.comp_apply]
    rw [change_var_oscillatory (a := -p) hN hx, neg_neg]

private lemma stableDiff_param_re_im (α ℓ₁ ℓ₂ : ℝ) :
    (Complex.exp (Complex.I * Real.pi * α / 2) * (ℓ₁ : ℂ) +
      Complex.exp (-Complex.I * Real.pi * α / 2) * (ℓ₂ : ℂ)).re =
      Real.cos (Real.pi * α / 2) * (ℓ₁ + ℓ₂) ∧
    (Complex.exp (Complex.I * Real.pi * α / 2) * (ℓ₁ : ℂ) +
      Complex.exp (-Complex.I * Real.pi * α / 2) * (ℓ₂ : ℂ)).im =
      Real.sin (Real.pi * α / 2) * (ℓ₁ - ℓ₂) := by
  have h1 : Complex.exp (Complex.I * Real.pi * α / 2) =
      Complex.exp (((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  have h2 : Complex.exp (-Complex.I * Real.pi * α / 2) =
      Complex.exp (((-(Real.pi * α / 2) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  constructor
  · simp only [h1, h2, Complex.add_re, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg]; ring
  · simp only [h1, h2, Complex.add_im, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg]; ring

private lemma charFun_map_sub_neg_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α ℓ₁ ℓ₂ : ℝ} (hα : 0 < α)
    {Y₁ Y₂ : Ω → ℝ} (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P, 0 ≤ Y₂ ω)
    (hY₁_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₁ ω) ∂P = Real.exp (-t ^ α * ℓ₁))
    (hY₂_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₂ ω) ∂P = Real.exp (-t ^ α * ℓ₂))
    (hindep : IndepFun Y₁ Y₂ P) {u : ℝ} (hu : 0 < u) :
    charFun (P.map (fun ω ↦ Y₁ ω - Y₂ ω)) (-u) =
      Complex.exp (-(Complex.exp (Complex.I * Real.pi * α / 2) * (ℓ₁ : ℂ) +
        Complex.exp (-Complex.I * Real.pi * α / 2) * (ℓ₂ : ℂ)) * ((u ^ α : ℝ) : ℂ)) := by
  rw [charFun_map_sub_eq hα hY₁_meas hY₂_meas hY₁_nn hY₂_nn hY₁_lap hY₂_lap hindep (-u),
    abs_neg, abs_of_pos hu, Real.sign_of_neg (neg_lt_zero.mpr hu)]
  have e1 : -Complex.I * Real.pi * α * ((-1 : ℝ) : ℂ) / 2 = Complex.I * Real.pi * α / 2 := by
    push_cast; ring
  have e2 : Complex.I * Real.pi * α * ((-1 : ℝ) : ℂ) / 2 = -Complex.I * Real.pi * α / 2 := by
    push_cast; ring
  rw [e1, e2]

/-- **Exact negative fractional moment of the positive part of the difference of two independent
positive strictly `α`-stable random variables.** For `α ∈ (0, 1)`, `ℓ₁, ℓ₂ > 0`, `p ∈ (-1, 0)`,
and independent a.e. nonnegative `Y₁, Y₂` with Laplace transforms `exp (-t ^ α * ℓᵢ)`,
`∫ ω, (max (Y₁ ω - Y₂ ω) 0) ^ p ∂P` equals the explicit Gamma--complex-power expression. -/
theorem integral_max_sub_zero_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α ℓ₁ ℓ₂ p : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hℓ₁ : 0 < ℓ₁)
    (hℓ₂ : 0 < ℓ₂) (hp : p ∈ Ioo (-1 : ℝ) 0)
    {Y₁ Y₂ : Ω → ℝ} (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P, 0 ≤ Y₂ ω)
    (hY₁_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₁ ω) ∂P = Real.exp (-t ^ α * ℓ₁))
    (hY₂_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₂ ω) ∂P = Real.exp (-t ^ α * ℓ₂))
    (hindep : IndepFun Y₁ Y₂ P) :
    ∫ ω, (max (Y₁ ω - Y₂ ω) 0) ^ p ∂P =
      (Real.Gamma (-p / α) * Real.Gamma (p + 1) / (Real.pi * α)) *
        (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
          (Complex.exp (Complex.I * Real.pi * α / 2) * (ℓ₁ : ℂ) +
            Complex.exp (-Complex.I * Real.pi * α / 2) * (ℓ₂ : ℂ)) ^
          ((p / α : ℝ) : ℂ)).re := by
  let w : ℂ := Complex.exp (Complex.I * Real.pi * α / 2) * (ℓ₁ : ℂ) +
    Complex.exp (-Complex.I * Real.pi * α / 2) * (ℓ₂ : ℂ)
  have hsub_meas : Measurable (fun ω ↦ Y₁ ω - Y₂ ω) := hY₁_meas.sub hY₂_meas
  have hcos : 0 < Real.cos (Real.pi * α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hα.1], by nlinarith [Real.pi_pos, hα.2]⟩
  have hw_re : 0 < w.re := by
    rw [(stableDiff_param_re_im α ℓ₁ ℓ₂).1]; exact mul_pos hcos (add_pos hℓ₁ hℓ₂)
  have hchar_neg (u : ℝ) (hu : 0 < u) :
      ∫ ω, Complex.exp (-Complex.I * (u : ℂ) * ((Y₁ ω - Y₂ ω : ℝ) : ℂ)) ∂P =
        Complex.exp (-w * ((u ^ α : ℝ) : ℂ)) := by
    rw [← charFun_map_sub_neg_pos hα.1 hY₁_meas hY₂_meas hY₁_nn hY₂_nn hY₁_lap hY₂_lap hindep hu,
      charFun_apply_real, integral_map hsub_meas.aemeasurable (by fun_prop)]
    congr 1; ext ω; congr 1; push_cast; ring
  have hae_ne : ∀ᵐ ω ∂P, Y₁ ω - Y₂ ω ≠ 0 := by
    obtain ⟨hμ, _, _, _⟩ := hasBoundedDensity_map_sub hα hℓ₁ hℓ₂ hY₁_meas hY₂_meas hY₁_nn hY₂_nn
      hY₁_lap hY₂_lap hindep
    refine ae_iff.mpr ?_
    have hset : {ω | ¬ Y₁ ω - Y₂ ω ≠ 0} = (fun ω ↦ Y₁ ω - Y₂ ω) ⁻¹' ({0} : Set ℝ) := by ext; simp
    rw [hset, ← Measure.map_apply hsub_meas (measurableSet_singleton 0), hμ,
      withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have hfubini (N : ℝ) (hN : 0 ≤ N) :
      ∫ ω, (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
          ∫ u in Ioc (0 : ℝ) N, ((u ^ (-p - 1) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (u : ℂ) * ((Y₁ ω - Y₂ ω : ℝ) : ℂ))).re ∂P =
        (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
          ∫ u in Ioc (0 : ℝ) N, ((u ^ (-p - 1) : ℝ) : ℂ) *
            Complex.exp (-w * ((u ^ α : ℝ) : ℂ))).re := by
    have hu_int : IntegrableOn (fun u : ℝ ↦ u ^ (-p - 1)) (Ioc (0 : ℝ) N) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [hp.2])).1
    have hprod_int : Integrable (Function.uncurry fun ω (u : ℝ) ↦
        ((u ^ (-p - 1) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (u : ℂ) * ((Y₁ ω - Y₂ ω : ℝ) : ℂ)))
        (P.prod (volume.restrict (Ioc (0 : ℝ) N))) := by
      refine ((integrable_const (1 : ℝ)).mul_prod hu_int).mono'
        (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
        with q hq
      rcases q with ⟨ω, u⟩
      simp only [Function.uncurry_apply_pair, one_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hq.1.le _), Complex.norm_exp]
      rw [show (-Complex.I * (u : ℂ) * ((Y₁ ω - Y₂ ω : ℝ) : ℂ)).re = 0 by simp,
        Real.exp_zero, mul_one]
    have hint_inner : Integrable (fun ω ↦
        Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
          ∫ u in Ioc (0 : ℝ) N, ((u ^ (-p - 1) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (u : ℂ) * ((Y₁ ω - Y₂ ω : ℝ) : ℂ))) P :=
      hprod_int.integral_prod_left.const_mul _
    change ∫ ω, Complex.reCLM (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
        ∫ u in Ioc (0 : ℝ) N, ((u ^ (-p - 1) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (u : ℂ) * ((Y₁ ω - Y₂ ω : ℝ) : ℂ))) ∂P = _
    rw [Complex.reCLM.integral_comp_comm hint_inner, integral_const_mul, Complex.reCLM_apply,
      MeasureTheory.integral_integral_swap hprod_int]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      rw [integral_const_mul, hchar_neg u hu.1]
  have hlhs_lim : Tendsto (fun N : ℝ ↦
      ∫ ω, (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
          ∫ u in Ioc (0 : ℝ) N, ((u ^ (-p - 1) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (u : ℂ) * ((Y₁ ω - Y₂ ω : ℝ) : ℂ))).re ∂P)
      atTop (𝓝 ((Real.pi / Real.Gamma (p + 1)) * ∫ ω, (max (Y₁ ω - Y₂ ω) 0) ^ p ∂P)) := by
    rw [← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ (1 / (-p) + 3) * |Y₁ ω - Y₂ ω| ^ p)
      (.of_forall fun N ↦ Complex.continuous_re.comp_aestronglyMeasurable
        ((((by fun_prop : Measurable fun q : Ω × ℝ ↦ ((q.2 ^ (-p - 1) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (q.2 : ℂ) * ((Y₁ q.1 - Y₂ q.1 : ℝ) : ℂ))).stronglyMeasurable
            |>.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) N))).const_mul _
          |>.aestronglyMeasurable)))
      ?_ ((integrable_abs_sub_rpow hα hℓ₁ hℓ₂ hp hY₁_meas hY₂_meas hY₁_nn hY₂_nn hY₁_lap hY₂_lap
        hindep).const_mul _)
      (by filter_upwards [hae_ne] with ω hω; exact tendsto_re_oscillatory hp hω)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
    filter_upwards [hae_ne] with ω hω
    rw [Real.norm_eq_abs]
    calc _ ≤ ‖Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
              ∫ u in Ioc (0 : ℝ) N, ((u ^ (-p - 1) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (u : ℂ) * ((Y₁ ω - Y₂ ω : ℝ) : ℂ))‖ :=
            Complex.abs_re_le_norm _
      _ = ‖∫ u in Ioc (0 : ℝ) N, ((u ^ (-p - 1) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (u : ℂ) * ((Y₁ ω - Y₂ ω : ℝ) : ℂ))‖ := by
          rw [norm_mul, Complex.norm_exp,
            show (Complex.I * Real.pi * (p + 1) / 2).re = 0 by simp, Real.exp_zero, one_mul]
      _ ≤ (1 / (-p) + 3) * |Y₁ ω - Y₂ ω| ^ p := norm_oscillatory_le hp hN hω
  have hrhs_int : IntegrableOn (fun u : ℝ ↦ ((u ^ (-p - 1) : ℝ) : ℂ) *
      Complex.exp (-w * ((u ^ α : ℝ) : ℂ))) (Ioi (0 : ℝ)) volume := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -p - 1) (p := α) (b := w.re)
      (by linarith [hp.2]) hα.1 hw_re).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _),
      Complex.norm_exp, show (-w * ((u ^ α : ℝ) : ℂ)).re = -w.re * u ^ α by simp]
  have hrhs_lim : Tendsto (fun N : ℝ ↦
      (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
        ∫ u in Ioc (0 : ℝ) N, ((u ^ (-p - 1) : ℝ) : ℂ) *
          Complex.exp (-w * ((u ^ α : ℝ) : ℂ))).re)
      atTop (𝓝 ((Real.Gamma (-p / α) / α) *
        (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) * w ^ ((p / α : ℝ) : ℂ)).re)) := by
    have hIoi := intervalIntegral_tendsto_integral_Ioi 0 hrhs_int tendsto_id
    have hval := integral_Ioi_rpow_mul_cexp_neg_mul_rpow hα.1 (neg_pos.mpr hp.2) hw_re
    rw [show -(-p / α) = p / α by ring] at hval
    rw [hval] at hIoi
    have h1 := (Complex.continuous_re.tendsto _).comp
      (hIoi.const_mul (Complex.exp (Complex.I * Real.pi * (p + 1) / 2)))
    have hre : (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) *
        (((Real.Gamma (-p / α) / α : ℝ) : ℂ) * w ^ ((p / α : ℝ) : ℂ))).re =
        (Real.Gamma (-p / α) / α) *
          (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) * w ^ ((p / α : ℝ) : ℂ)).re := by
      rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, Complex.re_ofReal_mul]
    rw [hre] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
    dsimp only [Function.comp_apply, id_eq]
    rw [intervalIntegral.integral_of_le hN]
  have heq := tendsto_nhds_unique
    (hlhs_lim.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN; exact hfubini N hN))
    hrhs_lim
  have hGp1 : Real.Gamma (p + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hp.1])).ne'
  have hsolve : ∫ ω, (max (Y₁ ω - Y₂ ω) 0) ^ p ∂P =
      (Real.Gamma (p + 1) / Real.pi) * ((Real.Gamma (-p / α) / α) *
        (Complex.exp (Complex.I * Real.pi * (p + 1) / 2) * w ^ ((p / α : ℝ) : ℂ)).re) := by
    rw [← heq, ← mul_assoc, show Real.Gamma (p + 1) / Real.pi * (Real.pi / Real.Gamma (p + 1)) = 1
      by field_simp [hGp1, Real.pi_ne_zero], one_mul]
  rw [hsolve]; ring

end ComplexGammaAndMoment

/-! ### Part 4: Non-Vacuity Witnesses (`α = 1/2`) and Sharpness at `p = -1` -/

section WitnessesAndSharpness

/-- Non-vacuity witness at `α = 1/2`: if `Z` has the standard Gaussian distribution
`gaussianReal 0 1` and `ℓ > 0`, then `Y z = ℓ ^ 2 / (2 * z ^ 2)` is nonnegative, measurable, and
has Laplace transform `exp (-t ^ (1 / 2) * ℓ)` for all `t > 0`. -/
theorem integral_exp_neg_mul_div_sq_gaussianReal {ℓ : ℝ} (hℓ : 0 < ℓ) {t : ℝ} (ht : 0 < t) :
    ∫ z : ℝ, Real.exp (-t * (ℓ ^ 2 / (2 * z ^ 2))) ∂gaussianReal 0 1 =
      Real.exp (-t ^ (1 / 2 : ℝ) * ℓ) := by
  have hc : 0 < ℓ ^ 2 / 2 := by positivity
  have hlaw : HasLaw (fun z : ℝ ↦ 0 + (ℓ ^ 2 / 2) / z ^ 2)
      (TauCeti.Probability.levyMeasure 0 (ℓ ^ 2 / 2)) (gaussianReal 0 1) :=
    TauCeti.Probability.hasLaw_levyMeasure_of_hasLaw_gaussianReal hc 0
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hmgf := TauCeti.Probability.mgf_of_hasLaw_levyMeasure hc hlaw (t := -t) (by linarith)
  simp only [mgf, zero_add, zero_mul, zero_sub] at hmgf
  rw [show (fun z : ℝ ↦ Real.exp (-t * (ℓ ^ 2 / (2 * z ^ 2)))) =
      fun z : ℝ ↦ Real.exp (-t * ((ℓ ^ 2 / 2) / z ^ 2)) by ext z; congr 1; ring,
    hmgf, ← Real.sqrt_eq_rpow]
  congr 1
  rw [show -2 * (ℓ ^ 2 / 2) * -t = t * ℓ ^ 2 by ring, Real.sqrt_mul ht.le, Real.sqrt_sq hℓ.le,
    neg_mul]

/-- Active non-vacuity witness on `(gaussianReal 0 1).prod (gaussianReal 0 1)` satisfying every
hypothesis of `integral_max_sub_zero_rpow` with `α = 1/2` and arbitrary `ℓ₁, ℓ₂ > 0`. -/
theorem indepFun_stableHalf_prod {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let Y₁ : ℝ × ℝ → ℝ := fun z ↦ ℓ₁ ^ 2 / (2 * z.1 ^ 2)
    let Y₂ : ℝ × ℝ → ℝ := fun z ↦ ℓ₂ ^ 2 / (2 * z.2 ^ 2)
    Measurable Y₁ ∧ Measurable Y₂ ∧
      (∀ᵐ z ∂P, 0 ≤ Y₁ z) ∧ (∀ᵐ z ∂P, 0 ≤ Y₂ z) ∧
      (∀ t : ℝ, 0 < t → ∫ z, Real.exp (-t * Y₁ z) ∂P = Real.exp (-t ^ (1 / 2 : ℝ) * ℓ₁)) ∧
      (∀ t : ℝ, 0 < t → ∫ z, Real.exp (-t * Y₂ z) ∂P = Real.exp (-t ^ (1 / 2 : ℝ) * ℓ₂)) ∧
      IndepFun Y₁ Y₂ P := by
  refine ⟨by fun_prop, by fun_prop, ae_of_all _ fun _ ↦ by positivity,
    ae_of_all _ fun _ ↦ by positivity, ?_, ?_, ?_⟩
  · intro t ht
    have hm : Measurable (fun x : ℝ ↦ Real.exp (-t * (ℓ₁ ^ 2 / (2 * x ^ 2)))) := by fun_prop
    rw [← MeasureTheory.integral_map (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
      measurable_fst.aemeasurable hm.aestronglyMeasurable,
      Measure.map_fst_prod, measure_univ, one_smul]
    exact integral_exp_neg_mul_div_sq_gaussianReal hℓ₁ ht
  · intro t ht
    have hm : Measurable (fun x : ℝ ↦ Real.exp (-t * (ℓ₂ ^ 2 / (2 * x ^ 2)))) := by fun_prop
    rw [← MeasureTheory.integral_map (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
      measurable_snd.aemeasurable hm.aestronglyMeasurable,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact integral_exp_neg_mul_div_sq_gaussianReal hℓ₂ ht
  · have hcoord : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      simp [Measure.map_fst_prod, Measure.map_snd_prod]
    exact hcoord.comp
      (by fun_prop : Measurable fun x : ℝ ↦ ℓ₁ ^ 2 / (2 * x ^ 2))
      (by fun_prop : Measurable fun x : ℝ ↦ ℓ₂ ^ 2 / (2 * x ^ 2))

/-- Exact value of the Fourier-inversion density of `Y₁ - Y₂` at `0`, and strict positivity. -/
theorem charFunDensity_map_sub_zero_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α ℓ₁ ℓ₂ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hℓ₁ : 0 < ℓ₁)
    (hℓ₂ : 0 < ℓ₂) {Y₁ Y₂ : Ω → ℝ} (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P, 0 ≤ Y₂ ω)
    (hY₁_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₁ ω) ∂P = Real.exp (-t ^ α * ℓ₁))
    (hY₂_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₂ ω) ∂P = Real.exp (-t ^ α * ℓ₂))
    (hindep : IndepFun Y₁ Y₂ P) :
    (P.map (fun ω ↦ Y₁ ω - Y₂ ω)).charFunDensity 0 =
      (Real.Gamma (1 / α) / (Real.pi * α)) *
        ((Complex.exp (Complex.I * Real.pi * α / 2) * (ℓ₁ : ℂ) +
          Complex.exp (-Complex.I * Real.pi * α / 2) * (ℓ₂ : ℂ)) ^
          ((-(1 / α) : ℝ) : ℂ)).re ∧
      0 < (P.map (fun ω ↦ Y₁ ω - Y₂ ω)).charFunDensity 0 := by
  let μ := P.map (fun ω ↦ Y₁ ω - Y₂ ω)
  let w : ℂ := Complex.exp (Complex.I * Real.pi * α / 2) * (ℓ₁ : ℂ) +
    Complex.exp (-Complex.I * Real.pi * α / 2) * (ℓ₂ : ℂ)
  have hcos : 0 < Real.cos (Real.pi * α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hα.1], by nlinarith [Real.pi_pos, hα.2]⟩
  have hsin : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hα.1])
      (by nlinarith [Real.pi_pos, hα.2])
  obtain ⟨hw_re_eq, hw_im_eq⟩ := stableDiff_param_re_im α ℓ₁ ℓ₂
  have hw_re : 0 < w.re := by rw [hw_re_eq]; exact mul_pos hcos (add_pos hℓ₁ hℓ₂)
  have hint := integrable_charFun_map_sub hα hℓ₁ hℓ₂ hY₁_meas hY₂_meas hY₁_nn hY₂_nn hY₁_lap hY₂_lap
    hindep
  have hval : μ.charFunDensity 0 = (Real.Gamma (1 / α) / (Real.pi * α)) *
      (w ^ ((-(1 / α) : ℝ) : ℂ)).re := by
    rw [Measure.charFunDensity_def]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    have hfold : ∫ t : ℝ, (charFun μ t).re = 2 * ∫ u in Ioi (0 : ℝ), (charFun μ (-u)).re := by
      rw [← integral_comp_abs (f := fun u : ℝ ↦ (charFun μ (-u)).re)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht, charFun_neg, Complex.conj_re]
      · rw [abs_of_neg ht, neg_neg]
    rw [show (fun t : ℝ ↦ Complex.reCLM (charFun μ t)) = fun t : ℝ ↦ (charFun μ t).re from rfl,
      hfold]
    have hIoi : ∫ u in Ioi (0 : ℝ), (charFun μ (-u)).re =
        ((Real.Gamma (1 / α) / α) * (w ^ ((-(1 / α) : ℝ) : ℂ)).re) := by
      have hint_w : IntegrableOn (fun u : ℝ ↦ Complex.exp (-w * ((u ^ α : ℝ) : ℂ)))
          (Ioi (0 : ℝ)) volume := by
        refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := α) (b := w.re)
          (by norm_num) hα.1 hw_re).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        rw [Real.rpow_zero, one_mul, Complex.norm_exp,
          show (-w * ((u ^ α : ℝ) : ℂ)).re = -w.re * u ^ α by simp]
      have hre_gam := congrArg Complex.re (integral_Ioi_rpow_mul_cexp_neg_mul_rpow hα.1 zero_lt_one
        hw_re)
      simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul,
        Complex.re_ofReal_mul] at hre_gam
      rw [← hre_gam, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_w]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        simp [μ, w, charFun_map_sub_neg_pos hα.1 hY₁_meas hY₂_meas hY₁_nn hY₂_nn hY₁_lap hY₂_lap
          hindep hu]
    rw [hIoi]; field_simp [Real.pi_ne_zero, hα.1.ne']
  refine ⟨hval, ?_⟩
  rw [hval]
  refine mul_pos (div_pos (Real.Gamma_pos_of_pos (div_pos zero_lt_one hα.1))
    (mul_pos Real.pi_pos hα.1)) ?_
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw_re; exact lt_irrefl _ hw_re
  have harg_mem : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
  have harg_lt : |w.arg| < Real.pi * α / 2 := by
    have harg_eq : w.arg = Real.arctan (w.im / w.re) := by
      rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp harg_mem).1 (abs_lt.mp harg_mem).2]
    have htan_eq : Real.arctan (Real.tan (Real.pi * α / 2)) = Real.pi * α / 2 :=
      Real.arctan_tan (by nlinarith [Real.pi_pos, hα.1]) (by nlinarith [Real.pi_pos, hα.2])
    rw [harg_eq, ← htan_eq]
    have hdiv_lt : |w.im / w.re| < Real.tan (Real.pi * α / 2) := by
      rw [hw_im_eq, hw_re_eq, abs_div, abs_mul, abs_mul, abs_of_pos hsin, abs_of_pos hcos,
        abs_of_pos (add_pos hℓ₁ hℓ₂), Real.tan_eq_sin_div_cos, ← div_mul_div_comm]
      have habs_lt : |ℓ₁ - ℓ₂| / (ℓ₁ + ℓ₂) < 1 := by
        rw [div_lt_one (add_pos hℓ₁ hℓ₂), abs_lt]; constructor <;> linarith
      exact (mul_lt_mul_of_pos_left habs_lt (div_pos hsin hcos)).trans_eq (mul_one _)
    rw [abs_lt] at hdiv_lt ⊢
    exact ⟨by rw [← Real.arctan_neg]; exact Real.arctan_strictMono hdiv_lt.1,
      Real.arctan_strictMono hdiv_lt.2⟩
  rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  simp only [Complex.log_re, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  rw [abs_lt] at harg_lt
  rw [show w.arg * -(1 / α) = -w.arg / α by ring]
  exact ⟨by rw [lt_div_iff₀ hα.1]; nlinarith [harg_lt.2],
    by rw [div_lt_iff₀ hα.1]; nlinarith [harg_lt.1]⟩

/-- Sharpness at `p = -1`: `(max (Y₁ - Y₂) 0) ^ (-1)` is never integrable for independent
nonnegative strictly `α`-stable `Y₁, Y₂` (`α ∈ (0, 1)`, `ℓ₁, ℓ₂ > 0`). -/
theorem not_integrable_max_sub_zero_rpow_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α ℓ₁ ℓ₂ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hℓ₁ : 0 < ℓ₁)
    (hℓ₂ : 0 < ℓ₂) {Y₁ Y₂ : Ω → ℝ} (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P, 0 ≤ Y₂ ω)
    (hY₁_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₁ ω) ∂P = Real.exp (-t ^ α * ℓ₁))
    (hY₂_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₂ ω) ∂P = Real.exp (-t ^ α * ℓ₂))
    (hindep : IndepFun Y₁ Y₂ P) :
    ¬ Integrable (fun ω ↦ (max (Y₁ ω - Y₂ ω) 0) ^ (-1 : ℝ)) P := by
  intro hint
  have hsub_meas : Measurable (fun ω ↦ Y₁ ω - Y₂ ω) := hY₁_meas.sub hY₂_meas
  obtain ⟨hμ, hcont, _, _⟩ := hasBoundedDensity_map_sub hα hℓ₁ hℓ₂ hY₁_meas hY₂_meas hY₁_nn hY₂_nn
    hY₁_lap hY₂_lap hindep
  have hf0 : 0 < (P.map (fun ω ↦ Y₁ ω - Y₂ ω)).charFunDensity 0 :=
    (charFunDensity_map_sub_zero_eq hα hℓ₁ hℓ₂ hY₁_meas hY₂_meas hY₁_nn hY₂_nn hY₁_lap hY₂_lap
      hindep).2
  obtain ⟨δ, hδ, hδ_le⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hf0)))
  have hmeas_max : Measurable (fun x : ℝ ↦ (max x 0) ^ (-1 : ℝ)) := by fun_prop
  have hIoo_μ : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo (0 : ℝ) δ)
      (P.map (fun ω ↦ Y₁ ω - Y₂ ω)) :=
    (((integrable_map_measure hmeas_max.aestronglyMeasurable hsub_meas.aemeasurable).mpr hint)
      |>.integrableOn).congr_fun
      (fun x hx ↦ by dsimp only; rw [max_eq_left hx.1.le]) measurableSet_Ioo
  have hIoo_vol : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo (0 : ℝ) δ) volume := by
    refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
    set c₀ : ℝ := (P.map (fun ω ↦ Y₁ ω - Y₂ ω)).charFunDensity 0 / 2
    have h1 : ENNReal.ofReal c₀ * ∫⁻ x in Ioo (0 : ℝ) δ, ‖x ^ (-1 : ℝ)‖ₑ ≤
        ∫⁻ x in Ioo (0 : ℝ) δ, ‖x ^ (-1 : ℝ)‖ₑ ∂(P.map (fun ω ↦ Y₁ ω - Y₂ ω)) := by
      rw [hμ, restrict_withDensity measurableSet_Ioo,
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
        ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hdist : dist x 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2
      simp only [Pi.mul_apply]
      gcongr
      exact (hδ_le hdist).le
    have hlt := h1.trans_lt hIoo_μ.hasFiniteIntegral
    by_contra htop
    rw [HasFiniteIntegral, not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (half_pos hf0)).ne'] at hlt
    exact lt_irrefl _ hlt
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mp hIoo_vol)

/-- Sharpness at `p = -1`: `|Y₁ - Y₂| ^ (-1)` is never integrable for independent nonnegative
strictly `α`-stable `Y₁, Y₂` (`α ∈ (0, 1)`, `ℓ₁, ℓ₂ > 0`). -/
theorem not_integrable_abs_sub_rpow_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α ℓ₁ ℓ₂ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hℓ₁ : 0 < ℓ₁)
    (hℓ₂ : 0 < ℓ₂) {Y₁ Y₂ : Ω → ℝ} (hY₁_meas : Measurable Y₁) (hY₂_meas : Measurable Y₂)
    (hY₁_nn : ∀ᵐ ω ∂P, 0 ≤ Y₁ ω) (hY₂_nn : ∀ᵐ ω ∂P, 0 ≤ Y₂ ω)
    (hY₁_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₁ ω) ∂P = Real.exp (-t ^ α * ℓ₁))
    (hY₂_lap : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (-t * Y₂ ω) ∂P = Real.exp (-t ^ α * ℓ₂))
    (hindep : IndepFun Y₁ Y₂ P) :
    ¬ Integrable (fun ω ↦ |Y₁ ω - Y₂ ω| ^ (-1 : ℝ)) P := by
  intro hint
  refine not_integrable_max_sub_zero_rpow_neg_one hα hℓ₁ hℓ₂ hY₁_meas hY₂_meas hY₁_nn hY₂_nn
    hY₁_lap hY₂_lap hindep ?_
  have hmeas : Measurable (fun ω ↦ (max (Y₁ ω - Y₂ ω) 0) ^ (-1 : ℝ)) := by fun_prop
  refine hint.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  rcases le_or_gt (Y₁ ω - Y₂ ω) 0 with h | h
  · rw [max_eq_right h, Real.zero_rpow (by norm_num)]; exact Real.rpow_nonneg (abs_nonneg _) _
  · rw [max_eq_left h.le, abs_of_pos h]

end WitnessesAndSharpness

end ProbabilityTheory
