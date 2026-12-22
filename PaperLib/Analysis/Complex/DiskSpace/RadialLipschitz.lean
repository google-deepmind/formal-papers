/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import TauCeti.Analysis.Calculus.PeriodicDeriv

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Boundary Regularity, Radial Lipschitz Derivatives, and Quadratic Taylor Decay in $H^p(\mathbb{D})$

This module develops the boundary-regularity and Hardy–Littlewood radial Lipschitz theory for
`Complex.DiskHardySpace p` ($1 \le p < \infty$), extending `RadialDensity`:

1. **Negative Fourier modes of Hardy boundary values**: `fourierCoeff_boundaryLp_of_lt_zero` shows
   that every strictly negative Fourier coefficient of `boundaryLp p f` vanishes, yielding the full
   characterization `fourierCoeff_boundaryLp`.
2. **Boundary derivative lift and Poisson representation of `deriv f`**: for any `1`-periodic
   differentiable map `F : ℝ → ℂ` with continuous derivative, defines the normalized rotated
   boundary derivative `boundaryDerivLift F`, proves its periodicity, continuity, and integration-
   by-parts Fourier coefficient formula `fourierCoeff_boundaryDerivLift`, and establishes the
   Poisson integral representation `deriv_apply_eq_poissonIntegral` and uniform interior bound
   `norm_deriv_apply_le` whenever `boundaryLp p f` agrees a.e. with the circle lift of `F`.
3. **Hardy–Littlewood radial Lipschitz transfer and $O(1/n^2)$ Taylor decay**: when `deriv F` is
   globally Lipschitz on `ℝ`, proves circle-chord Lipschitz regularity of `boundaryDerivLift F` via
   Jordan's inequality (`norm_sub_le_norm_circleChar_sub`), proves the Hardy–Littlewood radial
   Lipschitz theorem for `deriv f` on `0 ≤ r < 1` (`exists_lipschitz_deriv_radial`) and on the
   extended radial domain `r ∈ Set.Ioc 0 1` (`radialDerivExt`,
   `exists_lipschitz_radialDerivExt_Ioc`, `tendstoUniformly_deriv_radial_boundaryDerivLift`),
   deduces quadratic Taylor coefficient decay `‖taylorCoeffCLM p n f‖ ≤ C / n^2`
   (`exists_norm_taylorCoeffCLM_le_div_sq`), and establishes everywhere pointwise convergence of the
   Fourier–Taylor series to `F` (`hasSum_taylorCoeffCLM_mul_exp_of_boundary_deriv`).
4. **Witnesses and sharpness**: verifies all hypotheses jointly on `monomial p 2`
   (`witness_monomial_two`), shows that `powerSubOne 2 (1 / 4)` violates boundedness of `deriv f`
   (`not_bounded_deriv_powerSubOne`), and constructs an explicit $C^1(\mathbb{T})$ Hardy function
   whose Taylor coefficients fail to decay like $O(1 / n^2)$
   (`not_taylorCoeff_sq_decay_of_lacunaryC1`).

## References

* Joel L. Schiff, *The Arithmetic Fourier Transform*, arXiv:2012.06963 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate Interval

namespace Complex.DiskHardySpace

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]; exact hr1

/-! ### Section 1: Vanishing of Negative Fourier Modes of `boundaryLp` -/

section NegativeFourier

private lemma integral_fourier_ne_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ θ : AddCircle (1 : ℝ), (AddCircle.fourier (T := 1) k θ : ℂ) ∂unitCircleMeasure = 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hc := congrFun (AddCircle.fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-k)
  rw [Pi.single_eq_of_ne (by omega)] at hc
  simpa [AddCircle.fourierCoeff, AddCircle.fourier_neg, smul_eq_mul,
    unitCircleMeasure_def] using hc

private lemma tendsto_integral_radialSliceLp_mul {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {χ : AddCircle (1 : ℝ) → ℂ} (hχ_cont : Continuous χ) (hχ_norm : ∀ θ, ‖χ θ‖ = 1) :
    Tendsto (fun r : ℝ ↦ ∫ θ,
        ((if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 f
          else 0 : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
          AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂unitCircleMeasure)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ, (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂unitCircleMeasure)) := by
  set μ := unitCircleMeasure; set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal Fact.out
  let uFn : ℝ → Lp ℂ q μ := fun r ↦
    if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 f else 0
  let bv : Lp ℂ q μ := boundaryLp p f
  have hint_mul : ∀ v : Lp ℂ q μ,
      Integrable (fun θ ↦ (v : AddCircle (1 : ℝ) → ℂ) θ * χ θ) μ := fun v ↦
    Integrable.mono' ((Lp.memLp v).integrable hq1).norm
      (((Lp.memLp v).integrable hq1).aestronglyMeasurable.mul hχ_cont.aestronglyMeasurable)
      (Eventually.of_forall fun θ ↦ by rw [norm_mul, hχ_norm, mul_one])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun r ↦ ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_radialSliceLp_boundaryLp p f))
  rw [← integral_sub (hint_mul (uFn r)) (hint_mul bv)]
  calc ‖∫ θ, ((uFn r : AddCircle (1 : ℝ) → ℂ) θ * χ θ -
          (bv : AddCircle (1 : ℝ) → ℂ) θ * χ θ) ∂μ‖
      ≤ ∫ θ, ‖((uFn r - bv : Lp ℂ q μ) : AddCircle (1 : ℝ) → ℂ) θ‖ ∂μ :=
        (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
          ((Lp.coeFn_sub (uFn r) bv).mono fun θ hθ ↦ by
            dsimp only; rw [← sub_mul, norm_mul, hχ_norm, mul_one, hθ, Pi.sub_apply]))
    _ = (eLpNorm (uFn r - bv : Lp ℂ q μ) 1 μ).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
          ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp _).integrable hq1),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    _ ≤ ‖uFn r - bv‖ := by
        rw [Lp.norm_def]; exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
          (eLpNorm_le_eLpNorm_of_exponent_le hq1)

private lemma fourierCoeff_boundaryLp_neg_succ {p : ℝ} [Fact (1 ≤ p)] (n : ℕ)
    (f : DiskHardySpace p) :
    AddCircle.fourierCoeff (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) (-((n + 1 : ℕ) : ℤ)) = 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set μ := unitCircleMeasure
  let χ : AddCircle (1 : ℝ) → ℂ := fun θ ↦ (AddCircle.fourier (T := 1) ((n + 1 : ℕ) : ℤ) θ : ℂ)
  have hχ_norm : ∀ θ : AddCircle (1 : ℝ), ‖χ θ‖ = 1 := fun θ ↦ by
    change ‖(AddCircle.fourier (T := 1) ((n + 1 : ℕ) : ℤ) θ : ℂ)‖ = 1
    rw [AddCircle.fourier_apply, Circle.norm_coe]
  have hχ_cont : Continuous χ := (AddCircle.fourier (T := 1) ((n + 1 : ℕ) : ℤ)).continuous
  have hlim := tendsto_integral_radialSliceLp_mul f hχ_cont hχ_norm
  have hzero : (fun r : ℝ ↦ ∫ θ, ((if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        radialSliceLp p r hr.1 hr.2 f else 0 : Lp ℂ (ENNReal.ofReal p) μ) :
          AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂μ) =ᶠ[𝓝[<] (1 : ℝ)] 0 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hcongr_r : ∫ θ, ((if hr : r ∈ Set.Ico (0 : ℝ) 1 then
          radialSliceLp p r hr.1 hr.2 f else 0 : Lp ℂ (ENNReal.ofReal p) μ) :
            AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂μ =
        ∫ θ, f ((r : ℂ) * circleChar θ) * χ θ ∂μ := by
      rw [dite_eq_left ⟨hr0.le, hr1⟩]
      exact integral_congr_ae ((radialSliceLp_ae_eq r hr0.le hr1 f).mono fun θ hθ ↦ by
        dsimp only at hθ ⊢; rw [hθ])
    rw [Pi.zero_apply, hcongr_r]
    let term : ℕ → AddCircle (1 : ℝ) → ℂ :=
      fun k θ ↦ (taylorCoeffCLM p k f * (r : ℂ) ^ k) * circleChar θ ^ k * χ θ
    have hsum_enorm : ∑' k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ ≠ ∞ := by
      have hpt : ∀ k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ =
          ENNReal.ofReal (‖taylorCoeffCLM p k f‖ * r ^ k) := fun k ↦ by
        have he : ∀ θ, ‖term k θ‖ₑ =
            ENNReal.ofReal (‖taylorCoeffCLM p k f‖ * r ^ k) := fun θ ↦ by
          dsimp [term]
          rw [← ofReal_norm, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_circleChar,
            one_pow, mul_one, hχ_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        simp_rw [he, lintegral_const, measure_univ, mul_one]
      simp_rw [hpt, ← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le k))
        (summable_norm_taylorCoeff_mul_pow f hr0.le hr1)]; exact ENNReal.ofReal_ne_top
    have htsum_eq : (fun θ : AddCircle (1 : ℝ) ↦ f ((r : ℂ) * circleChar θ) * χ θ) =
        fun θ ↦ ∑' k : ℕ, term k θ := funext fun θ ↦ by
      rw [← (hasSum_taylorCoeffCLM_mul_pow f (mul_circleChar_mem_ball hr0.le hr1 θ)).tsum_eq,
        ← tsum_mul_right]; congr 1; funext k; dsimp [term]; rw [mul_pow]; ring
    rw [htsum_eq, integral_tsum (f := term) (fun k ↦
      ((continuous_const.mul (continuous_circleChar.pow k)).mul hχ_cont).aestronglyMeasurable)
      hsum_enorm]
    have hterm_zero : ∀ k : ℕ, ∫ θ, term k θ ∂μ = 0 := fun k ↦ by
      have heq : (fun θ : AddCircle (1 : ℝ) ↦ circleChar θ ^ k * χ θ) =
          fun θ ↦ (AddCircle.fourier (T := 1) ((k : ℤ) + ((n + 1 : ℕ) : ℤ)) θ : ℂ) :=
              funext fun θ ↦ by
        change circleChar θ ^ k * (AddCircle.fourier (T := 1) ((n + 1 : ℕ) : ℤ) θ : ℂ) = _
        rw [circleChar_pow, AddCircle.fourier_add]
      rw [show term k = fun θ ↦ (taylorCoeffCLM p k f * (r : ℂ) ^ k) *
            (circleChar θ ^ k * χ θ) from funext fun _ ↦ mul_assoc _ _ _,
        integral_const_mul, heq, integral_fourier_ne_zero (by omega), mul_zero]
    simp_rw [hterm_zero, tsum_zero]
  have hint_zero : ∫ θ, (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂μ = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)
  rw [AddCircle.fourierCoeff, ← unitCircleMeasure_def, neg_neg]
  simpa [χ, smul_eq_mul, mul_comm] using hint_zero

/-- For every negative integer `k < 0`, the `k`-th Fourier coefficient of `boundaryLp p f`
vanishes. -/
theorem fourierCoeff_boundaryLp_of_lt_zero {p : ℝ} [Fact (1 ≤ p)] {k : ℤ} (hk : k < 0)
    (f : DiskHardySpace p) :
    AddCircle.fourierCoeff (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) k = 0 := by
  have hk_eq : k = -(((-k - 1).toNat + 1 : ℕ) : ℤ) := by omega
  rw [hk_eq]
  exact fourierCoeff_boundaryLp_neg_succ (-k - 1).toNat f

/-- Complete Fourier coefficient formula for `boundaryLp p f`: `taylorCoeffCLM p k.toNat f` for
`0 ≤ k` and `0` for `k < 0`. -/
theorem fourierCoeff_boundaryLp {p : ℝ} [Fact (1 ≤ p)] (k : ℤ) (f : DiskHardySpace p) :
    AddCircle.fourierCoeff (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) k =
      if 0 ≤ k then taylorCoeffCLM p k.toNat f else 0 := by
  split_ifs with hk
  · lift k to ℕ using hk
    simpa using fourierCoeff_boundaryLp_nat p k f
  · exact fourierCoeff_boundaryLp_of_lt_zero (not_le.mp hk) f

end NegativeFourier

/-! ### Section 2: Boundary Derivative Lift, Integration by Parts, and Poisson Formula -/

section BoundaryDerivPoisson

/-- The normalized rotated boundary derivative
`t ↦ (2 * Real.pi * Complex.I)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) * deriv F t`
of a `1`-periodic differentiable function `F : ℝ → ℂ`. -/
noncomputable def boundaryDerivLift (F : ℝ → ℂ) : ℝ → ℂ :=
  fun t ↦ (2 * Real.pi * Complex.I)⁻¹ *
    Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) * deriv F t

/-- Definitional formula for `boundaryDerivLift`. -/
theorem boundaryDerivLift_def (F : ℝ → ℂ) (t : ℝ) :
    boundaryDerivLift F t = (2 * Real.pi * Complex.I)⁻¹ *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) * deriv F t := rfl

/-- If `F : ℝ → ℂ` is `1`-periodic, then `boundaryDerivLift F` is also `1`-periodic. -/
theorem periodic_boundaryDerivLift {F : ℝ → ℂ} (hper : Function.Periodic F 1) :
    Function.Periodic (boundaryDerivLift F) 1 := fun t ↦ by
  have hderiv : deriv F (t + 1) = deriv F t := hper.deriv t
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * ((t + 1 : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((t + 1 : ℝ) : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) + (-(2 * (Real.pi : ℂ) * Complex.I)) by
      push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  simp only [boundaryDerivLift_def, hderiv, hexp]

/-- If `deriv F` is continuous, then `boundaryDerivLift F` is continuous. -/
theorem continuous_boundaryDerivLift {F : ℝ → ℂ} (hcont : Continuous (deriv F)) :
    Continuous (boundaryDerivLift F) := by
  unfold boundaryDerivLift; fun_prop

private lemma continuous_periodic_lift {g : ℝ → ℂ} {hper : Function.Periodic g 1}
    (hg : Continuous g) : Continuous (hper.lift : AddCircle (1 : ℝ) → ℂ) :=
  continuous_coinduced_dom.mpr hg

/-- Pointwise circle identity relating `hper.deriv.lift` and
`(periodic_boundaryDerivLift hper).lift`. -/
theorem two_pi_mul_I_mul_circleChar_mul_boundaryDerivLift {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (θ : AddCircle (1 : ℝ)) :
    2 * Real.pi * Complex.I * circleChar θ * ((periodic_boundaryDerivLift hper).lift θ) =
      hper.deriv.lift θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    change 2 * Real.pi * Complex.I * circleChar (t : AddCircle (1 : ℝ)) *
        boundaryDerivLift F t = deriv F t
    rw [circleChar_coe_real, boundaryDerivLift_def]
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) +
          -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = 0 by ring, Complex.exp_zero]
    calc 2 * (Real.pi : ℂ) * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) * deriv F t)
        = (2 * (Real.pi : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
            (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))) * deriv F t := by ring
      _ = deriv F t := by rw [mul_inv_cancel₀ h2pi, hexp, one_mul, one_mul]

/-- Inverted circle identity expressing `(periodic_boundaryDerivLift hper).lift θ` in terms of
`hper.deriv.lift θ`. -/
theorem boundaryDerivLift_lift_eq_inv_mul_deriv_lift {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (θ : AddCircle (1 : ℝ)) :
    (periodic_boundaryDerivLift hper).lift θ =
      (2 * Real.pi * Complex.I * circleChar θ)⁻¹ * hper.deriv.lift θ := by
  have hne : (2 * Real.pi * Complex.I * circleChar θ) ≠ 0 :=
    mul_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) (circleChar_ne_zero θ)
  rw [← two_pi_mul_I_mul_circleChar_mul_boundaryDerivLift hper θ, ← mul_assoc,
    inv_mul_cancel₀ hne, one_mul]

/-- Integration-by-parts identity for Fourier coefficients of `boundaryDerivLift F`:
for every `m : ℤ`, `fourierCoeff H m = (m + 1 : ℂ) * fourierCoeff F (m + 1)`. -/
theorem fourierCoeff_boundaryDerivLift {F : ℝ → ℂ} (hper : Function.Periodic F 1)
    (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F)) (m : ℤ) :
    AddCircle.fourierCoeff ((periodic_boundaryDerivLift hper).lift : AddCircle (1 : ℝ) → ℂ) m =
      (m + 1 : ℂ) * AddCircle.fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) (m + 1) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,
    AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add, one_div, inv_one, one_smul]
  have hlhs_congr : (∫ x in (0 : ℝ)..1, AddCircle.fourier (T := 1) (-m) (x : AddCircle (1 : ℝ)) •
        (periodic_boundaryDerivLift hper).lift (x : AddCircle (1 : ℝ))) =
      (2 * Real.pi * Complex.I)⁻¹ * ∫ x in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) * (x : ℂ)) * deriv F x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Function.Periodic.lift_coe, smul_eq_mul, AddCircle.fourier_coe_apply, Complex.ofReal_one,
      div_one, boundaryDerivLift_def]
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m + 1 : ℤ) : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ)) *
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * deriv F x)
        = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ)) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) * deriv F x := by ring
      _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m + 1 : ℤ) : ℂ) * (x : ℂ)) *
              deriv F x) := by rw [hexp, mul_assoc]
  let u : ℝ → ℂ := fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) * (x : ℂ))
  let c : ℂ := -2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ)
  let u' : ℝ → ℂ := fun x ↦ c * u x
  have hu : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt u (u' x) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    exact (hlin.cexp).congr_deriv (by dsimp [u, u']; ring)
  have hv : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt F (deriv F x) x := fun x _ ↦ (hdiff x).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous u').intervalIntegrable 0 1) (hcont.intervalIntegrable 0 1)
  have hu1 : u 1 = 1 := by
    dsimp [u]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((m + 1 : ℤ) : ℂ) * 1 =
        (((-(m + 1) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hu0 : u 0 = 1 := by simp [u]
  have hF1 : F 1 = F 0 := by simpa using hper 0
  have hbdy : u 1 * F 1 - u 0 * F 0 = 0 := by rw [hu1, hu0, hF1, sub_self]
  have hrhs_congr : (∫ x in (0 : ℝ)..1, u x * F x) =
      ∫ x in (0 : ℝ)..1, AddCircle.fourier (T := 1) (-(m + 1)) (x : AddCircle (1 : ℝ)) •
        hper.lift (x : AddCircle (1 : ℝ)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Function.Periodic.lift_coe, smul_eq_mul, AddCircle.fourier_coe_apply, Complex.ofReal_one,
      div_one]
    dsimp [u]; congr 2; push_cast; ring
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hlhs_congr, hibp, hbdy, zero_sub,
    show (fun x ↦ u' x * F x) = fun x ↦ c * (u x * F x) from funext fun x ↦ mul_assoc c _ _,
    intervalIntegral.integral_const_mul, hrhs_congr]
  dsimp [c]; push_cast; field_simp [h2pi]

/-- For `k : ℕ`, the `k`-th Fourier coefficient of `(periodic_boundaryDerivLift hper).lift`
equals `(k + 1 : ℂ) * taylorCoeffCLM p (k + 1) f` whenever `boundaryLp p f =ᵐ hper.lift`. -/
theorem fourierCoeff_boundaryDerivLift_nat {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift) (k : ℕ) :
    AddCircle.fourierCoeff ((periodic_boundaryDerivLift hper).lift : AddCircle (1 : ℝ) →
        ℂ) (k : ℤ) =
      ((k + 1 : ℕ) : ℂ) * taylorCoeffCLM p (k + 1) f := by
  rw [fourierCoeff_boundaryDerivLift hper hdiff hcont (k : ℤ)]
  have hcongr := AddCircle.fourierCoeff_congr_ae (T := 1) (by
    simpa only [unitCircleMeasure_def] using hb.symm)
  have hfc := congrFun hcongr ((k : ℤ) + 1)
  rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
    fourierCoeff_boundaryLp_nat p (k + 1) f] at hfc
  rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, hfc]
  push_cast; rfl

/-- For every negative integer `m < 0`, the `m`-th Fourier coefficient of
`(periodic_boundaryDerivLift hper).lift` vanishes whenever `boundaryLp p f =ᵐ hper.lift`. -/
theorem fourierCoeff_boundaryDerivLift_of_lt_zero {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift)
    {m : ℤ} (hm : m < 0) :
    AddCircle.fourierCoeff ((periodic_boundaryDerivLift hper).lift : AddCircle (1 : ℝ) →
        ℂ) m = 0 := by
  rw [fourierCoeff_boundaryDerivLift hper hdiff hcont m]
  rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hm) with hm1 | hm1
  · have hm1c : (m : ℂ) + 1 = 0 := by exact_mod_cast hm1
    rw [hm1c, zero_mul]
  · have hcongr := AddCircle.fourierCoeff_congr_ae (T := 1) (by
      simpa only [unitCircleMeasure_def] using hb.symm)
    have hfc := congrFun hcongr (m + 1)
    rw [fourierCoeff_boundaryLp_of_lt_zero hm1 f] at hfc
    rw [hfc, mul_zero]

private lemma measurePreserving_subLeft_unitCircle (φ : AddCircle (1 : ℝ)) :
    MeasurePreserving (MeasurableEquiv.subLeft φ)
      unitCircleMeasure unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change MeasurePreserving (fun ψ : AddCircle (1 : ℝ) ↦ φ - ψ)
    unitCircleMeasure unitCircleMeasure
  rw [show (fun ψ : AddCircle (1 : ℝ) ↦ φ - ψ) = (· + φ) ∘ Neg.neg from
    funext fun ψ ↦ sub_eq_neg_add φ ψ, unitCircleMeasure_def]
  exact (MeasureTheory.measurePreserving_add_right _ φ).comp
    (MeasureTheory.Measure.measurePreserving_neg _)

private lemma hasSum_deriv_taylorCoeff_mul_pow {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * taylorCoeffCLM p (k + 1) f * z ^ k)
      (deriv f z) := by
  have hf_deriv : DifferentiableOn ℂ (deriv f) (Metric.ball (0 : ℂ) 1) :=
    f.differentiableOn.deriv isOpen_ball
  refine (Complex.hasSum_taylorSeries_on_ball hf_deriv hz).congr_fun fun k ↦ ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, ← iteratedDeriv_succ',
    show iteratedDeriv (k + 1) f 0 = (((k + 1).factorial : ℂ) * taylorCoeffCLM p (k + 1) f) by
      rw [taylorCoeffCLM_eq_iteratedDeriv]
      have hfac : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac],
    Nat.factorial_succ, Nat.cast_mul]
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hkfac]

/-- **Poisson integral representation of `deriv f`**: for `0 ≤ r < 1` and `φ : AddCircle (1 : ℝ)`,
`deriv f (r * circleChar φ)` equals the Poisson integral of `(periodic_boundaryDerivLift hper).lift`
whenever `boundaryLp p f =ᵐ[unitCircleMeasure] hper.lift`. -/
theorem deriv_apply_eq_poissonIntegral {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)) :
    deriv f ((r : ℂ) * circleChar φ) =
      ∫ ψ, poissonKernel r (φ - ψ) • ((periodic_boundaryDerivLift hper).lift ψ)
        ∂unitCircleMeasure := by
  set Hc : AddCircle (1 : ℝ) → ℂ := (periodic_boundaryDerivLift hper).lift
  have hHc_cont : Continuous Hc := continuous_periodic_lift (continuous_boundaryDerivLift hcont)
  obtain ⟨MH, hMH⟩ := isCompact_univ.exists_bound_of_continuousOn hHc_cont.continuousOn
  have hsum_pt : ∀ ψ : AddCircle (1 : ℝ),
      HasSum (fun m : ℤ ↦ (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m (φ - ψ)) * Hc ψ)
        (poissonKernel r (φ - ψ) • Hc ψ) := fun ψ ↦ by
    rw [Complex.real_smul]; exact (hasSum_poissonKernel hr0 hr1 (φ - ψ)).mul_right (Hc ψ)
  have hint_sum : HasSum
      (fun m : ℤ ↦ ∫ ψ, (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m (φ - ψ)) * Hc ψ
        ∂unitCircleMeasure)
      (∫ ψ, poissonKernel r (φ - ψ) • Hc ψ ∂unitCircleMeasure) := by
    refine hasSum_integral_of_dominated_convergence (fun (m : ℤ) _ ↦ r ^ m.natAbs * max MH 0)
      (fun m ↦ Continuous.aestronglyMeasurable
        ((continuous_const.mul ((AddCircle.fourier (T := 1) m).continuous.comp
          (continuous_const.sub continuous_id))).mul hHc_cont))
      (fun m ↦ Eventually.of_forall fun ψ ↦ ?_)
      (Eventually.of_forall fun _ ↦ (summable_rpow_natAbs hr0 hr1).mul_right _)
      (integrable_const _) (Eventually.of_forall hsum_pt)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _),
      AddCircle.fourier_apply, Circle.norm_coe, mul_one]
    exact mul_le_mul_of_nonneg_left ((hMH ψ trivial).trans (le_max_left _ _)) (pow_nonneg hr0 _)
  have hterm : ∀ m : ℤ,
      (∫ ψ, (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m (φ - ψ)) * Hc ψ
        ∂unitCircleMeasure) =
      if 0 ≤ m then ((m.toNat + 1 : ℕ) : ℂ) * taylorCoeffCLM p (m.toNat + 1) f *
        ((r : ℂ) * circleChar φ) ^ m.toNat else 0 := fun m ↦ by
    have hsplit : ∀ ψ : AddCircle (1 : ℝ),
        (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m (φ - ψ)) * Hc ψ =
        (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T := 1) m φ) *
          (AddCircle.fourier (T := 1) (-m) ψ • Hc ψ) := fun ψ ↦ by
      rw [smul_eq_mul, ← circleChar_zpow m (φ - ψ), ← circleChar_zpow m φ,
        ← circleChar_zpow (-m) ψ, sub_eq_add_neg, circleChar_add, mul_zpow, zpow_neg,
        ← inv_zpow, circleChar_inv, ← circleChar_neg]; ring
    simp_rw [hsplit, integral_const_mul]
    change (((r ^ m.natAbs : ℝ) : ℂ) * AddCircle.fourier (T :=
        1) m φ) * AddCircle.fourierCoeff Hc m = _
    split_ifs with hm
    · lift m to ℕ using hm
      rw [fourierCoeff_boundaryDerivLift_nat hper hdiff hcont f hb m,
        Int.toNat_natCast, Int.natAbs_natCast, ← circleChar_pow, mul_pow]
      push_cast; ring
    · rw [fourierCoeff_boundaryDerivLift_of_lt_zero hper hdiff hcont f hb (not_le.mp hm), mul_zero]
  simp_rw [hterm] at hint_sum
  have hint_nat : HasSum
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * taylorCoeffCLM p (k + 1) f *
        ((r : ℂ) * circleChar φ) ^ k)
      (∫ ψ, poissonKernel r (φ - ψ) • Hc ψ ∂unitCircleMeasure) := by
    have hsupp : ∀ m : ℤ, m ∉ Set.range (Int.ofNat : ℕ → ℤ) →
        (if 0 ≤ m then ((m.toNat + 1 : ℕ) : ℂ) * taylorCoeffCLM p (m.toNat + 1) f *
          ((r : ℂ) * circleChar φ) ^ m.toNat else 0) = 0 := fun m hm ↦ by
      have hlt : ¬ 0 ≤ m := fun h0 ↦ hm ⟨m.toNat, Int.toNat_of_nonneg h0⟩
      simp [hlt]
    simpa [Function.comp_def] using
      (Function.Injective.hasSum_iff Int.ofNat_injective hsupp).mpr hint_sum
  exact (hasSum_deriv_taylorCoeff_mul_pow f (mul_circleChar_mem_ball hr0 hr1 φ)).unique hint_nat

/-- Translated Poisson integral representation of `deriv f`. -/
theorem deriv_apply_eq_poissonIntegral_sub {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)) :
    deriv f ((r : ℂ) * circleChar φ) =
      ∫ ψ, poissonKernel r ψ • ((periodic_boundaryDerivLift hper).lift (φ - ψ))
        ∂unitCircleMeasure := by
  rw [deriv_apply_eq_poissonIntegral hper hdiff hcont f hb hr0 hr1 φ]
  have hsub := (measurePreserving_subLeft_unitCircle φ).integral_comp'
    (fun u : AddCircle (1 : ℝ) ↦
      poissonKernel r (φ - u) • (periodic_boundaryDerivLift hper).lift u)
  rw [← hsub]; congr 1; funext ψ
  change poissonKernel r (φ - (φ - ψ)) • (periodic_boundaryDerivLift hper).lift (φ - ψ) = _
  rw [sub_sub_cancel]

private lemma polar_rep_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∃ (r : ℝ) (φ : AddCircle (1 : ℝ)), 0 ≤ r ∧ r < 1 ∧ z = (r : ℂ) * circleChar φ := by
  by_cases hz0 : z = 0
  · subst hz0; exact ⟨0, 0, le_rfl, zero_lt_one, by simp⟩
  · refine ⟨‖z‖, ((Complex.arg z / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), norm_nonneg z,
      mem_ball_zero_iff.mp hz, ?_⟩
    rw [circleChar_coe_real]
    have he : 2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) =
        (Complex.arg z : ℂ) * Complex.I := by
      push_cast; field_simp [Real.pi_ne_zero]
    rw [he]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- Explicit uniform derivative bound on `Metric.ball (0 : ℂ) 1` in terms of any uniform bound
on `boundaryDerivLift F`. -/
theorem norm_deriv_apply_le_of_bound {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift)
    {B : ℝ} (hB : ∀ t : ℝ, ‖boundaryDerivLift F t‖ ≤ B)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv f z‖ ≤ B := by
  obtain ⟨r, φ, hr0, hr1, rfl⟩ := polar_rep_ball hz
  rw [deriv_apply_eq_poissonIntegral hper hdiff hcont f hb hr0 hr1 φ]
  have hBc : ∀ ψ : AddCircle (1 : ℝ), ‖(periodic_boundaryDerivLift hper).lift ψ‖ ≤ B := fun ψ ↦ by
    induction ψ using QuotientAddGroup.induction_on with
    | H t => exact hB t
  have hHc_cont : Continuous ((periodic_boundaryDerivLift hper).lift : AddCircle (1 : ℝ) → ℂ) :=
    continuous_periodic_lift (continuous_boundaryDerivLift hcont)
  have hint_lhs : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
      poissonKernel r (φ - ψ) • (periodic_boundaryDerivLift hper).lift ψ) unitCircleMeasure :=
    (((continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)).smul
      hHc_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun ψ : AddCircle (1 : ℝ) ↦ poissonKernel r (φ - ψ) * B)
      unitCircleMeasure :=
    (((continuous_poissonKernel hr0 hr1).comp (continuous_const.sub continuous_id)).mul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ‖∫ ψ, poissonKernel r (φ - ψ) • (periodic_boundaryDerivLift hper).lift ψ
          ∂unitCircleMeasure‖
      ≤ ∫ ψ, ‖poissonKernel r (φ - ψ) • (periodic_boundaryDerivLift hper).lift ψ‖
          ∂unitCircleMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ ψ, poissonKernel r (φ - ψ) * B ∂unitCircleMeasure := by
        refine integral_mono hint_lhs.norm hint_rhs fun ψ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (poissonKernel_nonneg hr0 hr1 _)]
        exact mul_le_mul_of_nonneg_left (hBc ψ) (poissonKernel_nonneg hr0 hr1 _)
    _ = B := by rw [integral_mul_const, integral_poissonKernel_sub hr0 hr1 φ, one_mul]

/-- Uniform interior derivative bound on `Metric.ball (0 : ℂ) 1` whenever `boundaryLp p f`
matches a `C^1` `1`-periodic boundary trace. -/
theorem norm_deriv_apply_le {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z‖ ≤ B := by
  have hHc_cont : Continuous ((periodic_boundaryDerivLift hper).lift : AddCircle (1 : ℝ) → ℂ) :=
    continuous_periodic_lift (continuous_boundaryDerivLift hcont)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hHc_cont.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun z hz ↦ ?_⟩
  exact norm_deriv_apply_le_of_bound hper hdiff hcont f hb (fun t ↦
    (hM (t : AddCircle (1 : ℝ)) trivial).trans (le_max_left M 1)) hz

end BoundaryDerivPoisson

/-! ### Section 3: Hardy–Littlewood Radial Lipschitz Regularity and $O(1/n^2)$ Taylor Decay -/

section RadialLipschitzAndDecay

private lemma addCircle_one_sub_rep (θ φ : AddCircle (1 : ℝ)) :
    ∃ v : ℝ, (v : AddCircle (1 : ℝ)) = θ - φ ∧ ‖θ - φ‖ = |v| ∧ |v| ≤ 1 / 2 ∧
      ‖circleChar θ - circleChar φ‖ ^ 2 = 4 * Real.sin (Real.pi * v) ^ 2 := by
  set δ : AddCircle (1 : ℝ) := θ - φ
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective δ
  have hv_coe : ((u - round u : ℝ) : AddCircle (1 : ℝ)) = δ := by
    rw [← hu, AddCircle.coe_sub]
    have hru : ((round u : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← mul_one (round u : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
        smul_zero]
    rw [hru, sub_zero]
  refine ⟨u - round u, hv_coe, by rw [← hu]; exact UnitAddCircle.norm_eq,
    abs_sub_round u, ?_⟩
  have hchord : ‖circleChar θ - circleChar φ‖ = ‖circleChar δ - 1‖ := by
    have hθ : θ = φ + δ := by dsimp [δ]; abel
    rw [hθ, circleChar_add, show circleChar φ * circleChar δ - circleChar φ =
        circleChar φ * (circleChar δ - 1) by ring, norm_mul, norm_circleChar, one_mul]
  rw [hchord, ← hv_coe, circleChar_coe_real,
    show 2 * (Real.pi : ℂ) * Complex.I * ((u - round u : ℝ) : ℂ) =
      ((2 * Real.pi * (u - round u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hcos : Real.cos (2 * Real.pi * (u - round u)) =
      1 - 2 * Real.sin (Real.pi * (u - round u)) ^ 2 := by
    have h := Real.cos_two_mul' (Real.pi * (u - round u))
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (u - round u))
    rw [show 2 * (Real.pi * (u - round u)) = 2 * Real.pi * (u - round u) by ring] at h
    linarith
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (u - round u))
  linarith [show (Real.cos (2 * Real.pi * (u - round u)) - 1) *
        (Real.cos (2 * Real.pi * (u - round u)) - 1) +
      (Real.sin (2 * Real.pi * (u - round u)) - 0) *
        (Real.sin (2 * Real.pi * (u - round u)) - 0) =
      (Real.sin (2 * Real.pi * (u - round u)) ^ 2 +
        Real.cos (2 * Real.pi * (u - round u)) ^ 2) -
        2 * Real.cos (2 * Real.pi * (u - round u)) + 1 by ring]

/-- Jordan chord lower bound on `AddCircle (1 : ℝ)`: `4 * ‖θ - φ‖ ≤ ‖circleChar θ - circleChar φ‖`.
-/
theorem norm_sub_le_norm_circleChar_sub (θ φ : AddCircle (1 : ℝ)) :
    4 * ‖θ - φ‖ ≤ ‖circleChar θ - circleChar φ‖ := by
  obtain ⟨v, _, hv_norm, hv_half, hsin_sq⟩ := addCircle_one_sub_rep θ φ
  have hpi : |Real.pi * v| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hj : 2 * |v| ≤ |Real.sin (Real.pi * v)| := by
    have h := Real.mul_abs_le_abs_sin hpi
    rw [abs_mul, abs_of_pos Real.pi_pos] at h
    have heq : 2 / Real.pi * (Real.pi * |v|) = 2 * |v| := by field_simp [Real.pi_ne_zero]
    rwa [heq] at h
  have hsq : (4 * |v|) ^ 2 ≤ ‖circleChar θ - circleChar φ‖ ^ 2 := by
    rw [hsin_sq]
    have h2 : (2 * |v|) ^ 2 ≤ |Real.sin (Real.pi * v)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hj 2
    rw [sq_abs] at h2; linarith [show (4 * |v|) ^ 2 = 4 * (2 * |v|) ^ 2 by ring]
  rw [hv_norm]; exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Chord upper bound on `AddCircle (1 : ℝ)`: `‖circleChar θ - circleChar φ‖ ≤ 2 * π * ‖θ - φ‖`. -/
theorem norm_circleChar_sub_le (θ φ : AddCircle (1 : ℝ)) :
    ‖circleChar θ - circleChar φ‖ ≤ 2 * Real.pi * ‖θ - φ‖ := by
  obtain ⟨v, _, hv_norm, _, hsin_sq⟩ := addCircle_one_sub_rep θ φ
  have hsq : ‖circleChar θ - circleChar φ‖ ^ 2 ≤ (2 * Real.pi * |v|) ^ 2 := by
    rw [hsin_sq]
    have h1 := Real.sin_sq_le_sq (x := Real.pi * v)
    rw [mul_pow, ← sq_abs v] at h1
    nlinarith [show (2 * Real.pi * |v|) ^ 2 = 4 * (Real.pi ^ 2 * |v| ^ 2) by ring]
  rw [hv_norm]; exact le_of_sq_le_sq hsq (by positivity)

/-- If `deriv F` is Lipschitz on `ℝ`, then `(periodic_boundaryDerivLift hper).lift` is circle-chord
Lipschitz on `AddCircle (1 : ℝ)`. -/
theorem exists_circle_chord_lipschitz_boundaryDerivLift {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hcont : Continuous (deriv F))
    {K : ℝ≥0} (hlip : LipschitzWith K (deriv F)) :
    ∃ L > (0 : ℝ), ∀ θ φ : AddCircle (1 : ℝ),
      ‖(periodic_boundaryDerivLift hper).lift θ - (periodic_boundaryDerivLift hper).lift φ‖ ≤
        L * ‖circleChar θ - circleChar φ‖ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_periodic_lift hcont (hper := hper.deriv)).continuousOn
  set M' : ℝ := max M 0
  set L : ℝ := (2 * Real.pi)⁻¹ * ((K : ℝ) / 4 + M') + 1
  refine ⟨L, by dsimp [L]; positivity, fun θ φ ↦ ?_⟩
  obtain ⟨v, hv_coe, hv_norm, _, _⟩ := addCircle_one_sub_rep θ φ
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective φ
  have hsv : ((s + v : ℝ) : AddCircle (1 : ℝ)) = θ := by
    rw [AddCircle.coe_add, hs, hv_coe, add_sub_cancel]
  have hl1 : (periodic_boundaryDerivLift hper).lift θ = boundaryDerivLift F (s + v) := by
    rw [← hsv]; rfl
  have hl2 : (periodic_boundaryDerivLift hper).lift φ = boundaryDerivLift F s := by
    rw [← hs]; rfl
  rw [hl1, hl2]
  have hsplit : boundaryDerivLift F (s + v) - boundaryDerivLift F s =
      (2 * Real.pi * Complex.I)⁻¹ *
        (Complex.exp (-2 * Real.pi * Complex.I * ((s + v : ℝ) : ℂ)) *
            (deriv F (s + v) - deriv F s) +
          (Complex.exp (-2 * Real.pi * Complex.I * ((s + v : ℝ) : ℂ)) -
            Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ))) * deriv F s) := by
    simp only [boundaryDerivLift_def]; ring
  have h2pi_norm : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hexp_norm : ‖Complex.exp (-2 * Real.pi * Complex.I * ((s + v : ℝ) : ℂ))‖ = 1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((s + v : ℝ) : ℂ) =
        ((-2 * Real.pi * (s + v) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hderiv_diff : ‖deriv F (s + v) - deriv F s‖ ≤ (K : ℝ) * |v| := by
    simpa [dist_eq_norm, Real.dist_eq, add_sub_cancel_left] using hlip.dist_le_mul (s + v) s
  have hv_chord : |v| ≤ (1 / 4 : ℝ) * ‖circleChar θ - circleChar φ‖ := by
    have h4 := norm_sub_le_norm_circleChar_sub θ φ; rw [hv_norm] at h4; linarith
  have hexp_diff : ‖Complex.exp (-2 * Real.pi * Complex.I * ((s + v : ℝ) : ℂ)) -
      Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ))‖ = ‖circleChar θ - circleChar φ‖ := by
    have h1 : Complex.exp (-2 * Real.pi * Complex.I * ((s + v : ℝ) : ℂ)) =
        star (circleChar θ) := by
      rw [← hsv, circleChar_coe_real, Complex.star_def, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    have h2 : Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ)) = star (circleChar φ) := by
      rw [← hs, circleChar_coe_real, Complex.star_def, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    rw [h1, h2, ← star_sub, norm_star]
  have hds_le : ‖deriv F s‖ ≤ M' := (hM (s : AddCircle (1 : ℝ)) trivial).trans (le_max_left M 0)
  rw [hsplit, norm_mul, h2pi_norm]
  calc (2 * Real.pi)⁻¹ * ‖Complex.exp (-2 * Real.pi * Complex.I * ((s + v : ℝ) : ℂ)) *
          (deriv F (s + v) - deriv F s) +
          (Complex.exp (-2 * Real.pi * Complex.I * ((s + v : ℝ) : ℂ)) -
            Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ))) * deriv F s‖
      ≤ (2 * Real.pi)⁻¹ * (‖Complex.exp (-2 * Real.pi * Complex.I * ((s + v : ℝ) : ℂ)) *
          (deriv F (s + v) - deriv F s)‖ +
          ‖(Complex.exp (-2 * Real.pi * Complex.I * ((s + v : ℝ) : ℂ)) -
            Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ))) * deriv F s‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((K : ℝ) * ((1 / 4 : ℝ) * ‖circleChar θ - circleChar φ‖) +
          ‖circleChar θ - circleChar φ‖ * M') := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · rw [norm_mul, hexp_norm, one_mul]
          exact hderiv_diff.trans (mul_le_mul_of_nonneg_left hv_chord K.coe_nonneg)
        · rw [norm_mul, hexp_diff]
          exact mul_le_mul_of_nonneg_left hds_le (norm_nonneg _)
    _ = ((2 * Real.pi)⁻¹ * ((K : ℝ) / 4 + M')) * ‖circleChar θ - circleChar φ‖ := by ring
    _ ≤ L * ‖circleChar θ - circleChar φ‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)

/-- Lipschitz continuity of `deriv f` on the interior closed disc `Metric.closedBall (0 : ℂ) (1/2)`.
-/
theorem exists_lipschitzOn_deriv_closedBall_half {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift) :
    ∃ C : ℝ, 0 < C ∧ ∀ z₁ ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      ∀ z₂ ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖deriv f z₁ - deriv f z₂‖ ≤ C * ‖z₁ - z₂‖ := by
  obtain ⟨B, hB_pos, hB⟩ := norm_deriv_apply_le hper hdiff hcont f hb
  have hdf_on : DifferentiableOn ℂ (deriv f) (Metric.ball (0 : ℂ) 1) :=
    f.differentiableOn.deriv Metric.isOpen_ball
  refine ⟨4 * B, by linarith, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  refine (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ hdf_on.differentiableAt (isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (by norm_num) hz)))
    (fun z hz ↦ ?_) hz₂ hz₁
  have hsub : Metric.closedBall z (1 / 4) ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 2 := add_le_add (mem_closedBall_iff_norm.mp hw)
          (mem_closedBall_zero_iff.mp hz)
      _ < 1 := by norm_num
  have hdc : DiffContOnCl ℂ (deriv f) (Metric.ball z (1 / 4)) :=
    (hdf_on.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hdc
    (fun w hw ↦ hB w (hsub (Metric.sphere_subset_closedBall hw)))).trans_eq (by ring)

private lemma radial_poisson_lipschitz {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift)
    {L : ℝ} (hL : ∀ θ φ : AddCircle (1 : ℝ),
      ‖(periodic_boundaryDerivLift hper).lift θ - (periodic_boundaryDerivLift hper).lift φ‖ ≤
        L * ‖circleChar θ - circleChar φ‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ₁ φ₂ : AddCircle (1 : ℝ)) :
    ‖deriv f ((r : ℂ) * circleChar φ₁) - deriv f ((r : ℂ) * circleChar φ₂)‖ ≤
      L * ‖circleChar φ₁ - circleChar φ₂‖ := by
  rw [deriv_apply_eq_poissonIntegral_sub hper hdiff hcont f hb hr0 hr1 φ₁,
    deriv_apply_eq_poissonIntegral_sub hper hdiff hcont f hb hr0 hr1 φ₂]
  set Hc : AddCircle (1 : ℝ) → ℂ := (periodic_boundaryDerivLift hper).lift
  have hHc_cont : Continuous Hc := continuous_periodic_lift (continuous_boundaryDerivLift hcont)
  have hint : ∀ φ : AddCircle (1 : ℝ), Integrable (fun ψ : AddCircle (1 : ℝ) ↦
      poissonKernel r ψ • Hc (φ - ψ)) unitCircleMeasure := fun φ ↦
    ((continuous_poissonKernel hr0 hr1).smul (hHc_cont.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub (hint φ₁) (hint φ₂),
    show (fun ψ : AddCircle (1 : ℝ) ↦
        poissonKernel r ψ • Hc (φ₁ - ψ) - poissonKernel r ψ • Hc (φ₂ - ψ)) =
      fun ψ ↦ poissonKernel r ψ • (Hc (φ₁ - ψ) - Hc (φ₂ - ψ)) from
        funext fun ψ ↦ (smul_sub (poissonKernel r ψ) _ _).symm]
  have hchord_shift : ∀ ψ : AddCircle (1 : ℝ),
      ‖circleChar (φ₁ - ψ) - circleChar (φ₂ - ψ)‖ = ‖circleChar φ₁ - circleChar φ₂‖ :=
    fun ψ ↦ by
      rw [sub_eq_add_neg φ₁ ψ, sub_eq_add_neg φ₂ ψ, circleChar_add, circleChar_add,
        ← sub_mul, norm_mul, norm_circleChar, mul_one]
  have hint_rhs : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
      poissonKernel r ψ * (L * ‖circleChar φ₁ - circleChar φ₂‖)) unitCircleMeasure :=
    ((continuous_poissonKernel hr0 hr1).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ‖∫ ψ, poissonKernel r ψ • (Hc (φ₁ - ψ) - Hc (φ₂ - ψ)) ∂unitCircleMeasure‖
      ≤ ∫ ψ, ‖poissonKernel r ψ • (Hc (φ₁ - ψ) - Hc (φ₂ - ψ))‖ ∂unitCircleMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ψ, poissonKernel r ψ * (L * ‖circleChar φ₁ - circleChar φ₂‖) ∂unitCircleMeasure := by
        refine integral_mono ((hint φ₁ |>.sub (hint φ₂)).congr (Eventually.of_forall fun ψ ↦
          (smul_sub (poissonKernel r ψ) _ _).symm)).norm hint_rhs fun ψ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (poissonKernel_nonneg hr0 hr1 ψ)]
        exact mul_le_mul_of_nonneg_left
          ((hL (φ₁ - ψ) (φ₂ - ψ)).trans_eq (by rw [hchord_shift]))
          (poissonKernel_nonneg hr0 hr1 ψ)
    _ = L * ‖circleChar φ₁ - circleChar φ₂‖ := by
        rw [integral_mul_const, integral_poissonKernel hr0 hr1, one_mul]

/-- **Hardy–Littlewood radial Lipschitz theorem**: for `f : DiskHardySpace p` whose boundary trace
`boundaryLp p f` coincides a.e. with a `1`-periodic `C^1` map `F` having Lipschitz derivative
`deriv F`, the radial slices of `deriv f` are uniformly Lipschitz on concentric circles
`0 ≤ r < 1`. -/
theorem exists_lipschitz_deriv_radial {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    {K : ℝ≥0} (hlip : LipschitzWith K (deriv F)) (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ φ₁ φ₂ : AddCircle (1 : ℝ),
      ‖deriv f ((r : ℂ) * circleChar φ₁) - deriv f ((r : ℂ) * circleChar φ₂)‖ ≤
        C * ‖(r : ℂ) * circleChar φ₁ - (r : ℂ) * circleChar φ₂‖ := by
  obtain ⟨L, hL_pos, hL⟩ := exists_circle_chord_lipschitz_boundaryDerivLift hper hcont hlip
  obtain ⟨C₂, _, hC₂⟩ := exists_lipschitzOn_deriv_closedBall_half hper hdiff hcont f hb
  refine ⟨max (2 * L) C₂, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun r hr0 hr1 φ₁ φ₂ ↦ ?_⟩
  rcases lt_or_ge r (1 / 2) with hr_lo | hr_hi
  · have hm : ∀ φ : AddCircle (1 : ℝ),
        (r : ℂ) * circleChar φ ∈ Metric.closedBall (0 : ℂ) (1 / 2) := fun φ ↦ by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0, norm_circleChar, mul_one]; exact hr_lo.le
    exact (hC₂ _ (hm φ₁) _ (hm φ₂)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · have hrad_scale : ‖circleChar φ₁ - circleChar φ₂‖ ≤
        2 * ‖(r : ℂ) * circleChar φ₁ - (r : ℂ) * circleChar φ₂‖ := by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      nlinarith [norm_nonneg (circleChar φ₁ - circleChar φ₂)]
    have hrad_mul : L * ‖circleChar φ₁ - circleChar φ₂‖ ≤
        (2 * L) * ‖(r : ℂ) * circleChar φ₁ - (r : ℂ) * circleChar φ₂‖ :=
      (mul_le_mul_of_nonneg_left hrad_scale hL_pos.le).trans_eq (by ring)
    exact (radial_poisson_lipschitz hper hdiff hcont f hb hL hr0 hr1 φ₁ φ₂).trans
      (hrad_mul.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

/-- Open-interval form `0 < r < 1` of `exists_lipschitz_deriv_radial`. -/
theorem exists_lipschitz_deriv_radial_Ioo {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    {K : ℝ≥0} (hlip : LipschitzWith K (deriv F)) (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ φ₁ φ₂ : AddCircle (1 : ℝ),
      ‖deriv f ((r : ℂ) * circleChar φ₁) - deriv f ((r : ℂ) * circleChar φ₂)‖ ≤
        C * ‖(r : ℂ) * circleChar φ₁ - (r : ℂ) * circleChar φ₂‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_lipschitz_deriv_radial hper hdiff hcont hlip f hb
  exact ⟨C, hC_pos, fun r hr φ₁ φ₂ ↦ hC r hr.1.le hr.2 φ₁ φ₂⟩

/-- Radial extension of `deriv f` up to the unit circle (`r ∈ [0, 1]`): equals
`deriv f ((r : ℂ) * circleChar φ)` for `r < 1` and `(periodic_boundaryDerivLift hper).lift φ`
for `r = 1`. -/
noncomputable def radialDerivExt (f : ℂ → ℂ) {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (r : ℝ) (φ : AddCircle (1 : ℝ)) : ℂ :=
  if r < 1 then deriv f ((r : ℂ) * circleChar φ)
  else (periodic_boundaryDerivLift hper).lift φ

/-- Definitional formula for `radialDerivExt`. -/
theorem radialDerivExt_def (f : ℂ → ℂ) {F : ℝ → ℂ} (hper : Function.Periodic F 1)
    (r : ℝ) (φ : AddCircle (1 : ℝ)) :
    radialDerivExt f hper r φ =
      if r < 1 then deriv f ((r : ℂ) * circleChar φ)
      else (periodic_boundaryDerivLift hper).lift φ := rfl

@[simp, grind =]
theorem radialDerivExt_of_lt_one (f : ℂ → ℂ) {F : ℝ → ℂ} (hper : Function.Periodic F 1)
    {r : ℝ} (hr : r < 1) (φ : AddCircle (1 : ℝ)) :
    radialDerivExt f hper r φ = deriv f ((r : ℂ) * circleChar φ) := by simp [radialDerivExt_def, hr]

@[simp, grind =]
theorem radialDerivExt_one (f : ℂ → ℂ) {F : ℝ → ℂ} (hper : Function.Periodic F 1)
    (φ : AddCircle (1 : ℝ)) :
    radialDerivExt f hper 1 φ = (periodic_boundaryDerivLift hper).lift φ := by
  simp [radialDerivExt_def]

/-- Boundary derivative relation at `r = 1`:
`2 * π * i * e^{2πi θ} * radialDerivExt f hper 1 θ = hper.deriv.lift θ`. -/
theorem two_pi_mul_I_mul_circleChar_mul_radialDerivExt_one (f : ℂ → ℂ) {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (θ : AddCircle (1 : ℝ)) :
    2 * Real.pi * Complex.I * circleChar θ * radialDerivExt f hper 1 θ =
      hper.deriv.lift θ := by
  rw [radialDerivExt_one]; exact two_pi_mul_I_mul_circleChar_mul_boundaryDerivLift hper θ

/-- Unified `r ∈ Set.Icc (0 : ℝ) 1` Hardy–Littlewood radial Lipschitz theorem for `radialDerivExt`.
-/
theorem exists_lipschitz_radialDerivExt_Icc {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    {K : ℝ≥0} (hlip : LipschitzWith K (deriv F)) (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ φ₁ φ₂ : AddCircle (1 : ℝ),
      ‖radialDerivExt f hper r φ₁ - radialDerivExt f hper r φ₂‖ ≤
        C * ‖(r : ℂ) * circleChar φ₁ - (r : ℂ) * circleChar φ₂‖ := by
  obtain ⟨L, hL_pos, hL⟩ := exists_circle_chord_lipschitz_boundaryDerivLift hper hcont hlip
  obtain ⟨C₁, _, hC₁⟩ := exists_lipschitz_deriv_radial hper hdiff hcont hlip f hb
  refine ⟨max L C₁, lt_of_lt_of_le hL_pos (le_max_left L C₁), fun r hr φ₁ φ₂ ↦ ?_⟩
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · simp only [radialDerivExt_one, Complex.ofReal_one, one_mul]
    exact (hL φ₁ φ₂).trans (mul_le_mul_of_nonneg_right (le_max_left L C₁) (norm_nonneg _))
  · simp only [radialDerivExt_of_lt_one f hper hr1]
    exact (hC₁ r hr.1 hr1 φ₁ φ₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right L C₁) (norm_nonneg _))

/-- Unified `r ∈ Set.Ioc (0 : ℝ) 1` Hardy–Littlewood radial Lipschitz theorem for `radialDerivExt`.
-/
theorem exists_lipschitz_radialDerivExt_Ioc {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    {K : ℝ≥0} (hlip : LipschitzWith K (deriv F)) (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ φ₁ φ₂ : AddCircle (1 : ℝ),
      ‖radialDerivExt f hper r φ₁ - radialDerivExt f hper r φ₂‖ ≤
        C * ‖(r : ℂ) * circleChar φ₁ - (r : ℂ) * circleChar φ₂‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_lipschitz_radialDerivExt_Icc hper hdiff hcont hlip f hb
  exact ⟨C, hC_pos, fun r hr φ₁ φ₂ ↦ hC r ⟨hr.1.le, hr.2⟩ φ₁ φ₂⟩

private lemma norm_sq_one_sub_mul_circleChar (r : ℝ) (ψ : AddCircle (1 : ℝ)) :
    ‖(1 : ℂ) - (r : ℂ) * circleChar ψ‖ ^ 2 =
      (1 - r) ^ 2 + r * ‖(1 : ℂ) - circleChar ψ‖ ^ 2 := by
  refine Complex.ofReal_injective ?_; push_cast
  rw [← Complex.mul_conj', ← Complex.mul_conj']
  have hc : circleChar ψ * (starRingEnd ℂ) (circleChar ψ) = 1 := by
    rw [Complex.mul_conj', norm_circleChar, Complex.ofReal_one, one_pow]
  simp only [map_sub, map_one, map_mul, Complex.conj_ofReal]
  calc (1 - (r : ℂ) * circleChar ψ) * (1 - (r : ℂ) * (starRingEnd ℂ) (circleChar ψ))
      = 1 - (r : ℂ) * (circleChar ψ + (starRingEnd ℂ) (circleChar ψ)) +
          (r : ℂ) ^ 2 * (circleChar ψ * (starRingEnd ℂ) (circleChar ψ)) := by ring
    _ = ((1 : ℂ) - r) ^ 2 + r * (1 - circleChar ψ - (starRingEnd ℂ) (circleChar ψ) +
          circleChar ψ * (starRingEnd ℂ) (circleChar ψ)) := by rw [hc]; ring
    _ = ((1 : ℂ) - r) ^ 2 + r * ((1 - circleChar ψ) * (1 - (starRingEnd ℂ) (circleChar ψ))) := by
        ring

/-- Uniform boundary convergence of `deriv f ((r : ℂ) * circleChar φ)` to
`(periodic_boundaryDerivLift hper).lift φ` as `r → 1⁻`. -/
theorem tendstoUniformly_deriv_radial_boundaryDerivLift {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift) :
    TendstoUniformly (fun (r : ℝ) φ ↦ deriv f ((r : ℂ) * circleChar φ))
      (periodic_boundaryDerivLift hper).lift (𝓝[<] (1 : ℝ)) := by
  set Hc : AddCircle (1 : ℝ) → ℂ := (periodic_boundaryDerivLift hper).lift
  have hHc_cont : Continuous Hc := continuous_periodic_lift (continuous_boundaryDerivLift hcont)
  have hHc_uc : UniformContinuous Hc := CompactSpace.uniformContinuous_of_continuous hHc_cont
  obtain ⟨MH, hMH⟩ := isCompact_univ.exists_bound_of_continuousOn hHc_cont.continuousOn
  set M : ℝ := max MH 0
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hHc_uc (ε / 2) (half_pos hε)
  set δ_c : ℝ := 4 * (1 / (2 * Real.pi) * δ)
  have hδ_c_pos : 0 < δ_c := by positivity
  set c_tail : ℝ := 4 * (2 * M + 1) / δ_c ^ 2
  have hc_tail_pos : 0 < c_tail := by dsimp [c_tail]; have : 0 ≤ M := le_max_right MH 0; positivity
  set η : ℝ := min (1 / 2) ((ε / 2) / c_tail)
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (half_pos hε) hc_tail_pos)
  filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - η < 1)] with r hr φ
  have hr_half : 1 / 2 ≤ r := by linarith [min_le_left (1 / 2 : ℝ) ((ε / 2) / c_tail), hr.1]
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := hr.2
  have h1r_lt : 1 - r < (ε / 2) / c_tail := by
    linarith [min_le_right (1 / 2 : ℝ) ((ε / 2) / c_tail), hr.1]
  rw [dist_eq_norm, norm_sub_rev,
    deriv_apply_eq_poissonIntegral_sub hper hdiff hcont f hb hr0 hr1 φ]
  have hint1 : Integrable (fun ψ : AddCircle (1 : ℝ) ↦ poissonKernel r ψ • Hc (φ - ψ))
      unitCircleMeasure :=
    ((continuous_poissonKernel hr0 hr1).smul (hHc_cont.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun ψ : AddCircle (1 : ℝ) ↦ poissonKernel r ψ • Hc φ)
      unitCircleMeasure :=
    ((continuous_poissonKernel hr0 hr1).smul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconst : ∫ ψ, poissonKernel r ψ • Hc φ ∂unitCircleMeasure = Hc φ := by
    rw [integral_smul_const, integral_poissonKernel hr0 hr1, one_smul]
  rw [← hconst, ← integral_sub hint1 hint2,
    show (fun ψ ↦ poissonKernel r ψ • Hc (φ - ψ) - poissonKernel r ψ • Hc φ) =
      fun ψ ↦ poissonKernel r ψ • (Hc (φ - ψ) - Hc φ) from
        funext fun ψ ↦ (smul_sub (poissonKernel r ψ) _ _).symm]
  let g_bd : AddCircle (1 : ℝ) → ℝ := fun ψ ↦
    poissonKernel r ψ * (ε / 2) + (4 * (1 - r) / δ_c ^ 2) * (2 * M)
  have hpt : ∀ ψ : AddCircle (1 : ℝ),
      ‖poissonKernel r ψ • (Hc (φ - ψ) - Hc φ)‖ ≤ g_bd ψ := fun ψ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (poissonKernel_nonneg hr0 hr1 ψ)]
    by_cases hψ : ‖ψ‖ < δ
    · have hHc_diff : ‖Hc (φ - ψ) - Hc φ‖ < ε / 2 := by
        simpa [dist_eq_norm] using hδ (by rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg])
      have hM0 : 0 ≤ M := le_max_right MH 0
      exact (mul_le_mul_of_nonneg_left hHc_diff.le (poissonKernel_nonneg hr0 hr1 ψ)).trans
        (le_add_of_nonneg_right (by have : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le; positivity))
    · have hψ_ge : δ ≤ ‖ψ‖ := not_lt.mp hψ
      have hcirc_ge : δ_c ≤ ‖(1 : ℂ) - circleChar ψ‖ := by
        rw [norm_sub_rev]
        have h4 := norm_sub_le_norm_circleChar_sub ψ 0; rw [sub_zero, circleChar_zero] at h4
        have h1 : 1 / (2 * Real.pi) * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le
          (div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity))
        have hpi : δ_c ≤ 4 * ‖ψ‖ := by dsimp [δ_c]; linarith
        exact hpi.trans h4
      have hpk_le : poissonKernel r ψ ≤ 4 * (1 - r) / δ_c ^ 2 := by
        rw [poissonKernel_def, norm_sq_one_sub_mul_circleChar]
        have hden_ge : (1 / 2) * δ_c ^ 2 ≤ (1 - r) ^ 2 + r * ‖(1 : ℂ) - circleChar ψ‖ ^ 2 := by
          have h1 : δ_c ^ 2 ≤ ‖(1 : ℂ) - circleChar ψ‖ ^ 2 :=
            pow_le_pow_left₀ hδ_c_pos.le hcirc_ge 2
          nlinarith [sq_nonneg (1 - r)]
        calc (1 - r ^ 2) / ((1 - r) ^ 2 + r * ‖(1 : ℂ) - circleChar ψ‖ ^ 2)
            ≤ (1 - r ^ 2) / ((1 / 2) * δ_c ^ 2) :=
              div_le_div_of_nonneg_left (by nlinarith [hr0, hr1]) (by positivity) hden_ge
          _ ≤ (2 * (1 - r)) / ((1 / 2) * δ_c ^ 2) :=
              div_le_div_of_nonneg_right (by nlinarith [hr1.le]) (by positivity)
          _ = 4 * (1 - r) / δ_c ^ 2 := by ring
      have hHc_bd : ‖Hc (φ - ψ) - Hc φ‖ ≤ 2 * M := by
        have h1 : ‖Hc (φ - ψ)‖ ≤ M := (hMH (φ - ψ) trivial).trans (le_max_left _ _)
        have h2 : ‖Hc φ‖ ≤ M := (hMH φ trivial).trans (le_max_left _ _)
        exact (norm_sub_le _ _).trans (by linarith)
      exact (mul_le_mul hpk_le hHc_bd (norm_nonneg _)
        (by have : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le; positivity)).trans
        (le_add_of_nonneg_left (mul_nonneg (poissonKernel_nonneg hr0 hr1 ψ) (half_pos hε).le))
  have hint_pk : Integrable (fun ψ : AddCircle (1 : ℝ) ↦ poissonKernel r ψ * (ε / 2))
      unitCircleMeasure :=
    ((continuous_poissonKernel hr0 hr1).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_g : Integrable g_bd unitCircleMeasure :=
    hint_pk.add (integrable_const _)
  have hmono := integral_mono
    ((hint1.sub hint2).congr (Eventually.of_forall fun ψ ↦
      (smul_sub (poissonKernel r ψ) _ _).symm)).norm hint_g hpt
  have hg_eval : ∫ ψ, g_bd ψ ∂unitCircleMeasure = ε / 2 + (4 * (1 - r) / δ_c ^ 2) * (2 * M) := by
    change ∫ ψ, (fun u ↦ poissonKernel r u * (ε / 2)) ψ +
      (fun _ ↦ (4 * (1 - r) / δ_c ^ 2) * (2 * M)) ψ ∂unitCircleMeasure = _
    rw [integral_add hint_pk (integrable_const _), integral_mul_const,
      integral_poissonKernel hr0 hr1, one_mul, integral_const,
      MeasureTheory.probReal_univ, one_smul]
  have htail_lt : (4 * (1 - r) / δ_c ^ 2) * (2 * M) < ε / 2 := by
    have h1 : (4 * (1 - r) / δ_c ^ 2) * (2 * M) ≤ c_tail * (1 - r) := by
      dsimp [c_tail]
      rw [show 4 * (1 - r) / δ_c ^ 2 * (2 * M) = (4 * (2 * M) / δ_c ^ 2) * (1 - r) by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (sub_nonneg.mpr hr1.le)
    calc (4 * (1 - r) / δ_c ^ 2) * (2 * M) ≤ c_tail * (1 - r) := h1
      _ < c_tail * ((ε / 2) / c_tail) := mul_lt_mul_of_pos_left h1r_lt hc_tail_pos
      _ = ε / 2 := mul_div_cancel₀ _ hc_tail_pos.ne'
  calc ‖∫ ψ, poissonKernel r ψ • (Hc (φ - ψ) - Hc φ) ∂unitCircleMeasure‖
      ≤ ∫ ψ, ‖poissonKernel r ψ • (Hc (φ - ψ) - Hc φ)‖ ∂unitCircleMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ψ, g_bd ψ ∂unitCircleMeasure := hmono
    _ = ε / 2 + (4 * (1 - r) / δ_c ^ 2) * (2 * M) := hg_eval
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- **Quadratic Taylor coefficient decay**: if `boundaryLp p f` matches a `1`-periodic `C^1` map
`F` with Lipschitz derivative, then `‖taylorCoeffCLM p n f‖ ≤ C / n^2` for all `n ≥ 1`. -/
theorem exists_norm_taylorCoeffCLM_le_div_sq {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    {K : ℝ≥0} (hlip : LipschitzWith K (deriv F)) (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖taylorCoeffCLM p n f‖ ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨L, hL_pos, hL⟩ := exists_circle_chord_lipschitz_boundaryDerivLift hper hcont hlip
  set Hc : AddCircle (1 : ℝ) → ℂ := (periodic_boundaryDerivLift hper).lift
  have hHc_cont : Continuous Hc := continuous_periodic_lift (continuous_boundaryDerivLift hcont)
  refine ⟨max (L * Real.pi) (‖taylorCoeffCLM p 1 f‖ + 1),
    lt_of_lt_of_le (mul_pos hL_pos Real.pi_pos) (le_max_left _ _), fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, one_pow, div_one]
    exact (le_add_of_le_of_nonneg le_rfl zero_le_one).trans (le_max_right _ _)
  · set k : ℕ := n - 1
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hnk : n = k + 1 := by omega
    set δ : ℝ := (2 * (k : ℝ))⁻¹
    set h : AddCircle (1 : ℝ) := (δ : AddCircle (1 : ℝ))
    have hfour_shift : ∀ θ : AddCircle (1 : ℝ),
        AddCircle.fourier (T := 1) (-(k : ℤ)) (θ + h) = -AddCircle.fourier (T :=
            1) (-(k : ℤ)) θ := fun θ ↦ by
      rw [← circleChar_zpow (-(k : ℤ)) (θ + h), ← circleChar_zpow (-(k : ℤ)) θ,
        circleChar_add, mul_zpow]
      have hk_ne_c : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hh_val : circleChar h ^ (-(k : ℤ)) = -1 := by
        rw [zpow_neg, zpow_natCast, circleChar_coe_real, ← Complex.exp_natCast_mul,
          show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (δ : ℂ)) =
            (Real.pi : ℂ) * Complex.I by dsimp [δ]; push_cast; field_simp [hk_ne_c],
          Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hh_val]; ring
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hmp : MeasurePreserving (MeasurableEquiv.addRight h)
        unitCircleMeasure unitCircleMeasure := by
      rw [unitCircleMeasure_def]
      exact MeasureTheory.measurePreserving_add_right AddCircle.haarAddCircle h
    have hint1 : Integrable (fun θ : AddCircle (1 : ℝ) ↦
        AddCircle.fourier (T := 1) (-(k : ℤ)) θ • Hc θ) unitCircleMeasure :=
      ((AddCircle.fourier (T :=
          1) (-(k : ℤ))).continuous.smul hHc_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun θ : AddCircle (1 : ℝ) ↦
        AddCircle.fourier (T := 1) (-(k : ℤ)) θ • Hc (θ + h)) unitCircleMeasure :=
      ((AddCircle.fourier (T := 1) (-(k : ℤ))).continuous.smul
        (hHc_cont.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfc_shift : AddCircle.fourierCoeff Hc (k : ℤ) =
        -∫ θ, AddCircle.fourier (T := 1) (-(k : ℤ)) θ • Hc (θ + h) ∂unitCircleMeasure := by
      have hsub := hmp.integral_comp'
        (fun θ : AddCircle (1 : ℝ) ↦ AddCircle.fourier (T := 1) (-(k : ℤ)) θ • Hc θ)
      rw [AddCircle.fourierCoeff, ← unitCircleMeasure_def, ← hsub]
      change ∫ θ, AddCircle.fourier (T := 1) (-(k : ℤ)) (θ + h) •
        Hc (θ + h) ∂unitCircleMeasure = _
      rw [show (fun θ : AddCircle (1 : ℝ) ↦
          AddCircle.fourier (T := 1) (-(k : ℤ)) (θ + h) • Hc (θ + h)) =
          fun θ ↦ -(AddCircle.fourier (T := 1) (-(k : ℤ)) θ • Hc (θ + h)) from
            funext fun θ ↦ by rw [hfour_shift θ, neg_smul],
        integral_neg]
    have htwo_fc : (2 : ℂ) * AddCircle.fourierCoeff Hc (k : ℤ) =
        ∫ θ, AddCircle.fourier (T := 1) (-(k : ℤ)) θ • (Hc θ - Hc (θ + h)) ∂unitCircleMeasure := by
      have hfc0 : AddCircle.fourierCoeff Hc (k : ℤ) =
          ∫ θ, AddCircle.fourier (T := 1) (-(k : ℤ)) θ • Hc θ ∂unitCircleMeasure := by
        rw [AddCircle.fourierCoeff, ← unitCircleMeasure_def]
      rw [show (2 : ℂ) * AddCircle.fourierCoeff Hc (k : ℤ) =
          AddCircle.fourierCoeff Hc (k : ℤ) + AddCircle.fourierCoeff Hc (k : ℤ) by ring]
      nth_rw 1 [hfc0]; nth_rw 1 [hfc_shift]
      rw [← sub_eq_add_neg, ← integral_sub hint1 hint2]
      congr 1; funext θ; rw [smul_sub]
    have hdiff_le : ∀ θ : AddCircle (1 : ℝ),
        ‖AddCircle.fourier (T := 1) (-(k : ℤ)) θ • (Hc θ - Hc (θ + h))‖ ≤ L * (Real.pi / (k : ℝ)) :=
      fun θ ↦ by
        rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
        refine (hL θ (θ + h)).trans (mul_le_mul_of_nonneg_left ?_ hL_pos.le)
        have hnorm_h : ‖θ - (θ + h)‖ ≤ δ := by
          rw [sub_add_cancel_left, norm_neg]
          rcases eq_or_lt_of_le hk1 with h1 | hk2
          · have hk_eq : k = 1 := h1.symm
            have hhalf := AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := h)
            dsimp [δ]; rw [hk_eq]; simpa using hhalf
          · rw [show h = (δ : AddCircle (1 : ℝ)) from rfl, UnitAddCircle.norm_eq]
            have hru : round δ = 0 := by
              rw [round_eq_zero_iff]; dsimp [δ]
              have h0 : (0 : ℝ) < (2 * (k : ℝ))⁻¹ := by positivity
              have h2k : (2 : ℝ) < 2 * (k : ℝ) := by
                have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                linarith
              have hlt : (2 * (k : ℝ))⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2k
              exact ⟨by linarith, by linarith⟩
            simp [hru, abs_of_pos (by positivity : 0 < δ)]
        calc ‖circleChar θ - circleChar (θ + h)‖
            ≤ 2 * Real.pi * ‖θ - (θ + h)‖ := norm_circleChar_sub_le θ (θ + h)
          _ ≤ 2 * Real.pi * δ := mul_le_mul_of_nonneg_left hnorm_h (by positivity)
          _ = Real.pi / (k : ℝ) := by
              dsimp [δ]; field_simp [Real.pi_ne_zero, hk_pos.ne']
    have hnorm_two : 2 * ‖AddCircle.fourierCoeff Hc (k : ℤ)‖ ≤ L * Real.pi / (k : ℝ) := by
      rw [← Complex.norm_ofNat, ← norm_mul, htwo_fc]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ θ, ‖AddCircle.fourier (T := 1) (-(k : ℤ)) θ • (Hc θ - Hc (θ + h))‖ ∂unitCircleMeasure
          ≤ ∫ _ : AddCircle (1 : ℝ), L * (Real.pi / (k : ℝ)) ∂unitCircleMeasure :=
            integral_mono ((hint1.sub hint2).congr (Eventually.of_forall fun θ ↦
              (smul_sub _ _ _).symm)).norm (integrable_const _) hdiff_le
        _ = L * Real.pi / (k : ℝ) := by
            rw [integral_const, MeasureTheory.probReal_univ, one_smul, mul_div_assoc]
    have hfc_val : AddCircle.fourierCoeff Hc (k : ℤ) = (n : ℂ) * taylorCoeffCLM p n f := by
      rw [hnk]; exact fourierCoeff_boundaryDerivLift_nat hper hdiff hcont f hb k
    rw [hfc_val, norm_mul, Complex.norm_natCast] at hnorm_two
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnk_le : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * k)
    have hfin : ‖taylorCoeffCLM p n f‖ ≤ (L * Real.pi) / (n : ℝ) ^ 2 := by
      have hmul_k : ‖taylorCoeffCLM p n f‖ * (2 * (k : ℝ) * (n : ℝ)) ≤ L * Real.pi := by
        calc ‖taylorCoeffCLM p n f‖ * (2 * (k : ℝ) * (n : ℝ))
            = (2 * ((n : ℝ) * ‖taylorCoeffCLM p n f‖)) * (k : ℝ) := by ring
          _ ≤ (L * Real.pi / (k : ℝ)) * (k : ℝ) :=
              mul_le_mul_of_nonneg_right hnorm_two hk_pos.le
          _ = L * Real.pi := div_mul_cancel₀ _ hk_pos.ne'
      have hstep : ‖taylorCoeffCLM p n f‖ ≤ L * Real.pi / (2 * (k : ℝ) * (n : ℝ)) :=
        (le_div_iff₀ (by positivity)).mpr hmul_k
      exact hstep.trans (div_le_div_of_nonneg_left (mul_pos hL_pos Real.pi_pos).le
        (by positivity) (by nlinarith))
    exact hfin.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma boundaryLp_ae_eq_circle_of_continuousOn {p : ℝ} [Fact (1 ≤ p)]
    (f : DiskHardySpace p) {G : ℂ → ℂ}
    (hG_cont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1))
    (hG_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z = f z) :
    (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ G (circleChar θ) := by
  let g_circ : AddCircle (1 : ℝ) → ℂ := fun ψ ↦ G (circleChar ψ)
  have hg_cont : Continuous g_circ :=
    hG_cont.comp_continuous continuous_circleChar fun ψ ↦ by
      rw [mem_closedBall_zero_iff, norm_circleChar]
  let g_cm : C(AddCircle (1 : ℝ), ℂ) := ⟨g_circ, hg_cont⟩
  let g_lp : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    ContinuousMap.toLp (ENNReal.ofReal p) unitCircleMeasure ℂ g_cm
  have hg_uc : UniformContinuousOn G (Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hG_cont
  have htend_g : Tendsto
      (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 f else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 g_lp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hg_uc ε hε
    filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (by linarith : 1 - δ < 1))] with r hr
    have hr0 : 0 ≤ r := le_trans (le_max_left 0 (1 - δ)) hr.1.le
    have hr1 : r < 1 := hr.2
    have h1r_lt : 1 - r < δ := by linarith [le_max_right 0 (1 - δ), hr.1]
    rw [dite_eq_left ⟨hr0, hr1⟩, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    have hae_sub : ((radialSliceLp p r hr0 hr1 f - g_lp :
        Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
        unitCircleMeasure] fun ψ ↦ f ((r : ℂ) * circleChar ψ) - g_circ ψ := by
      filter_upwards [Lp.coeFn_sub (radialSliceLp p r hr0 hr1 f) g_lp,
        radialSliceLp_ae_eq r hr0 hr1 f,
        ContinuousMap.coeFn_toLp (p := ENNReal.ofReal p) (μ := unitCircleMeasure) (𝕜 := ℂ) g_cm]
        with ψ h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; rfl
    have hcont_diff : Continuous (fun ψ : AddCircle (1 : ℝ) ↦
        ‖f ((r : ℂ) * circleChar ψ) - g_circ ψ‖) :=
      ((f.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar) fun ψ ↦
        mul_circleChar_mem_ball hr0 hr1 ψ).sub hg_cont).norm
    obtain ⟨ψ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_diff.continuousOn
    let B : ℝ := ‖f ((r : ℂ) * circleChar ψ₀) - g_circ ψ₀‖
    have hB_lt : B < ε := by
      have hdist : dist ((r : ℂ) * circleChar ψ₀) (circleChar ψ₀) < δ := by
        rw [dist_eq_norm, show (r : ℂ) * circleChar ψ₀ - circleChar ψ₀ =
            ((r - 1 : ℝ) : ℂ) * circleChar ψ₀ by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr hr1.le),
          norm_circleChar, mul_one]; linarith
      dsimp [B]; rw [← hG_eq _ (mul_circleChar_mem_ball hr0 hr1 ψ₀)]
      change ‖G ((r : ℂ) * circleChar ψ₀) - G (circleChar ψ₀)‖ < ε
      rw [← dist_eq_norm]
      exact hδ _ (Metric.ball_subset_closedBall (mul_circleChar_mem_ball hr0 hr1 ψ₀)) _
        (by rw [mem_closedBall_zero_iff, norm_circleChar]) hdist
    have hnorm_le : ‖radialSliceLp p r hr0 hr1 f - g_lp‖ ≤ B := by
      rw [Lp.norm_def, eLpNorm_congr_ae hae_sub]
      have hle_eLp := MeasureTheory.eLpNorm_le_of_ae_bound (μ := unitCircleMeasure)
        (p := ENNReal.ofReal p)
        (((Lp.aestronglyMeasurable (radialSliceLp p r hr0 hr1 f - g_lp)).congr hae_sub))
        (Eventually.of_forall fun ψ ↦ hmax trivial)
      rw [measure_univ, ENNReal.one_rpow, one_mul] at hle_eLp
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_eLp).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg _))
    exact hnorm_le.trans_lt hB_lt
  rw [tendsto_nhds_unique (tendsto_radialSliceLp_boundaryLp p f) htend_g]
  exact ContinuousMap.coeFn_toLp (p := ENNReal.ofReal p) (μ := unitCircleMeasure) (𝕜 := ℂ) g_cm

private lemma summable_norm_taylorCoeffCLM_of_boundary_deriv {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    {K : ℝ≥0} (hlip : LipschitzWith K (deriv F)) (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffCLM p n f‖) := by
  obtain ⟨C, _, hC⟩ := exists_norm_taylorCoeffCLM_le_div_sq hper hdiff hcont hlip f hb
  rw [← summable_nat_add_iff 1]
  have hp2 : Summable (fun k : ℕ ↦ C / ((k + 1 : ℝ) ^ 2)) := by
    have h2 := Real.summable_one_div_nat_pow.mpr one_lt_two
    have h2' : Summable (fun k : ℕ ↦ C * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
      ((summable_nat_add_iff 1).mpr h2).mul_left C
    refine h2'.congr fun k ↦ ?_
    push_cast; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hp2
  simpa only [Nat.cast_add, Nat.cast_one] using hC (k + 1) (by omega)

/-- Pointwise convergence on the unit circle `AddCircle (1 : ℝ)`: for every `θ`, the
Taylor-Fourier series `∑' n, taylorCoeffCLM p n f * circleChar θ ^ n` has sum `hper.lift θ`. -/
theorem hasSum_taylorCoeffCLM_mul_circleChar_pow_of_boundary_deriv {p : ℝ} [Fact (1 ≤ p)]
    {F : ℝ → ℂ} (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F)
    (hcont : Continuous (deriv F)) {K : ℝ≥0} (hlip : LipschitzWith K (deriv F))
    (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift)
    (θ : AddCircle (1 : ℝ)) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM p n f * circleChar θ ^ n) (hper.lift θ) := by
  have hsum := summable_norm_taylorCoeffCLM_of_boundary_deriv hper hdiff hcont hlip f hb
  let G : ℂ → ℂ := fun z ↦ ∑' n : ℕ, taylorCoeffCLM p n f * z ^ n
  have hG_cont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1) := by
    refine continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_id.pow n)).continuousOn)
      hsum fun n z hz ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz))
  have hae_g_lift : (fun ψ ↦ G (circleChar ψ)) =ᵐ[unitCircleMeasure] hper.lift :=
    (boundaryLp_ae_eq_circle_of_continuousOn f hG_cont
      (fun z hz ↦ (hasSum_taylorCoeffCLM_mul_pow f hz).tsum_eq)).symm.trans hb
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hcirc_eq : (fun ψ ↦ G (circleChar ψ)) = hper.lift := by
    rw [unitCircleMeasure_def] at hae_g_lift
    exact MeasureTheory.Measure.eq_of_ae_eq hae_g_lift
      (hG_cont.comp_continuous continuous_circleChar fun ψ ↦ by
        rw [mem_closedBall_zero_iff, norm_circleChar])
      (continuous_periodic_lift hdiff.continuous)
  have hsum_θ : Summable (fun n : ℕ ↦ taylorCoeffCLM p n f * circleChar θ ^ n) :=
    Summable.of_norm (hsum.congr fun n ↦ by
      rw [norm_mul, norm_pow, norm_circleChar, one_pow, mul_one])
  rw [← congrFun hcirc_eq θ]
  exact hsum_θ.hasSum

/-- **Everywhere pointwise Fourier–Taylor expansion**: under the hypotheses of the
Hardy–Littlewood radial Lipschitz theorem, for every `t : ℝ`,
`HasSum (fun n : ℕ ↦ taylorCoeffCLM p n f * Complex.exp (2 * Real.pi * Complex.I * n * t)) (F t)`.
-/
theorem hasSum_taylorCoeffCLM_mul_exp_of_boundary_deriv {p : ℝ} [Fact (1 ≤ p)] {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) (hcont : Continuous (deriv F))
    {K : ℝ≥0} (hlip : LipschitzWith K (deriv F)) (f : DiskHardySpace p)
    (hb : (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift)
    (t : ℝ) :
    HasSum (fun n : ℕ ↦
      taylorCoeffCLM p n f * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)))
      (F t) := by
  have hs := hasSum_taylorCoeffCLM_mul_circleChar_pow_of_boundary_deriv hper hdiff hcont hlip f hb
    (t : AddCircle (1 : ℝ))
  refine hs.congr_fun fun n ↦ ?_
  rw [circleChar_coe_real, ← exp_natCast_mul]
  congr 2; ring

end RadialLipschitzAndDecay

/-! ### Section 4: Positive Witness and Sharpness Counterexamples -/

section WitnessesAndSharpness

private lemma boundaryLp_monomial_ae (p : ℝ) [Fact (1 ≤ p)] (m : ℕ) :
    (boundaryLp p (monomial p m) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ (AddCircle.fourier (T := 1) (m : ℤ) θ : ℂ) := by
  refine (boundaryLp_ae_eq_circle_of_continuousOn (monomial p m)
    (continuous_pow m).continuousOn (fun z hz ↦ (monomial_apply_of_mem m hz).symm)).trans ?_
  exact Eventually.of_forall fun θ ↦ circleChar_pow m θ

/-- **Joint intended-domain witness**: `monomial p 2` (`z ↦ z^2`) satisfies every hypothesis of the
Hardy–Littlewood radial Lipschitz and quadratic Taylor-decay theorems simultaneously. -/
theorem witness_monomial_two (p : ℝ) [Fact (1 ≤ p)] :
    let F : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (2 : ℂ) * (t : ℂ))
    ∃ (hper : Function.Periodic F 1) (K : ℝ≥0),
      Differentiable ℝ F ∧ Continuous (deriv F) ∧ LipschitzWith K (deriv F) ∧
      ((boundaryLp p (monomial p 2) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (monomial p 2) z = 2 * z) := by
  intro F
  have hper : Function.Periodic F 1 := fun t ↦ by
    dsimp [F]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (2 : ℂ) * ((t + 1 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (2 : ℂ) * (t : ℂ) +
          ((2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  set c : ℂ := 2 * Real.pi * Complex.I * (2 : ℂ)
  have hder : ∀ t : ℝ, HasDerivAt F (c * F t) t := fun t ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    exact (hlin.cexp).congr_deriv (by dsimp [F, c]; ring)
  have hdiff : Differentiable ℝ F := fun t ↦ (hder t).differentiableAt
  have hderiv_eq : deriv F = fun t ↦ c * F t := funext fun t ↦ (hder t).deriv
  have hcont : Continuous (deriv F) := by rw [hderiv_eq]; unfold F; fun_prop
  have hlip : LipschitzWith ‖c ^ 2‖₊ (deriv F) := by
    refine lipschitzWith_of_nnNorm_deriv_le (by rw [hderiv_eq]; unfold F; fun_prop) fun t ↦ ?_
    have hdd : HasDerivAt (deriv F) (c ^ 2 * F t) t := by
      rw [hderiv_eq]; simpa only [sq, mul_assoc] using (hder t).const_mul c
    rw [hdd.deriv, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, norm_mul]
    have hFn : ‖F t‖ = 1 := by
      dsimp [F]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (2 : ℂ) * (t : ℂ) =
          ((4 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hFn, mul_one]
  have hb : (boundaryLp p (monomial p 2) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift := by
    refine (boundaryLp_monomial_ae p 2).trans (Eventually.of_forall fun θ ↦ ?_)
    induction θ using QuotientAddGroup.induction_on with
    | H t =>
      rw [Function.Periodic.lift_coe]
      dsimp only
      rw [AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
      dsimp [F]; push_cast; ring_nf
  refine ⟨hper, ‖c ^ 2‖₊, hdiff, hcont, hlip, hb, fun z hz ↦ ?_⟩
  have hev : (monomial p 2 : ℂ → ℂ) =ᶠ[𝓝 z] fun w : ℂ ↦ w ^ 2 :=
    (isOpen_ball.eventually_mem hz).mono fun w hw ↦ monomial_apply_of_mem 2 hw
  rw [hev.deriv_eq]; simp

/-- **Sharpness witness 1**: membership in `DiskHardySpace 2` alone does not imply boundedness of
`deriv f` on `Metric.ball (0 : ℂ) 1` (nor radial Lipschitz regularity of `deriv f`), as witnessed
by `powerSubOne 2 (1 / 4 : ℂ)`. -/
theorem not_bounded_deriv_powerSubOne :
    let f : DiskHardySpace 2 := powerSubOne 2 (1 / 4 : ℂ) (by norm_num)
    ¬ ∃ B : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z‖ ≤ B := by
  intro f ⟨B, hB⟩
  set δ : ℝ := min (1 / 2) ((4 * (max B 0 + 1)) ^ (-(4 / 5 : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  set r : ℝ := 1 - δ
  have hr_nonneg : 0 ≤ r := by have : δ ≤ 1 / 2 := min_le_left _ _; linarith
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_nonneg]; linarith
  have hev : (f : ℂ → ℂ) =ᶠ[𝓝 (r : ℂ)] fun z : ℂ ↦ (1 - z) ^ (-(1 / 4 : ℂ)) :=
    (isOpen_ball.eventually_mem hr_mem).mono fun z hz ↦ powerSubOne_apply_of_mem _ _ hz
  have h1r_slit : (1 - (r : ℂ)) ∈ Complex.slitPlane := by
    left; simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; dsimp [r]; linarith
  have hder_pow : HasDerivAt (fun z : ℂ ↦ (1 - z) ^ (-(1 / 4 : ℂ)))
      ((-(1 / 4 : ℂ)) * (1 - (r : ℂ)) ^ (-(1 / 4 : ℂ) - 1) * (-1)) (r : ℂ) :=
    ((hasDerivAt_id (r : ℂ)).const_sub 1).cpow_const h1r_slit
  have hder_eq : deriv f (r : ℂ) = (1 / 4 : ℂ) * (1 - (r : ℂ)) ^ (-(5 / 4 : ℂ)) := by
    rw [hev.deriv_eq, hder_pow.deriv]; ring_nf
  have hnorm_eq : ‖deriv f (r : ℂ)‖ = (1 / 4 : ℝ) * δ ^ (-(5 / 4 : ℝ)) := by
    have h1r_real : (1 : ℂ) - (r : ℂ) = (δ : ℂ) := by dsimp [r]; push_cast; ring
    rw [hder_eq, h1r_real, norm_mul, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      show -(5 / 4 : ℂ) = ((-(5 / 4 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_real, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
  have hle : (1 / 4 : ℝ) * δ ^ (-(5 / 4 : ℝ)) ≤ B := hnorm_eq ▸ hB (r : ℂ) hr_mem
  have hpow_ge : (4 * (max B 0 + 1)) ≤ δ ^ (-(5 / 4 : ℝ)) := by
    calc 4 * (max B 0 + 1)
        = ((4 * (max B 0 + 1)) ^ (-(4 / 5 : ℝ))) ^ (-(5 / 4 : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ δ ^ (-(5 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hδ_pos (min_le_right _ _) (by norm_num)
  linarith [le_max_left B 0]

/-- **Sharpness witness 2 ($C^1(\mathbb{T})$ vs $C^{1,1}(\mathbb{T})$)**: there exists
`g : DiskHardySpace p` whose `boundaryLp p g` agrees everywhere with a `1`-periodic `C^1` function
`F : ℝ → ℂ` (`Differentiable ℝ F` and `Continuous (deriv F)`), yet `taylorCoeffCLM p n g` fails
to decay as $O(1 / n^2)$ (and hence `deriv F` cannot be globally Lipschitz on `ℝ`). -/
theorem not_taylorCoeff_sq_decay_of_lacunaryC1 (p : ℝ) [Fact (1 ≤ p)] :
    ∃ (g : DiskHardySpace p) (F : ℝ → ℂ) (hper : Function.Periodic F 1),
      Differentiable ℝ F ∧ Continuous (deriv F) ∧
      ((boundaryLp p g : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift) ∧
      (¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖taylorCoeffCLM p n g‖ ≤ C / (n : ℝ) ^ 2) ∧
      (¬ ∃ K : ℝ≥0, LipschitzWith K (deriv F)) := by
  let c : ℕ → ℝ := fun k ↦ (((k + 1 : ℝ) ^ 2) * (2 : ℝ) ^ k)⁻¹
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ by dsimp [c]; positivity
  have hc_sum : Summable c := by
    have h2 := Real.summable_one_div_nat_pow.mpr one_lt_two
    have hp2 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹) := by
      simpa only [Nat.cast_add, Nat.cast_one, one_div] using (summable_nat_add_iff 1).mpr h2
    refine Summable.of_nonneg_of_le (fun k ↦ (hc_pos k).le) (fun k ↦ ?_) hp2
    dsimp [c]; rw [inv_le_inv₀ (by positivity) (by positivity)]
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith [sq_pos_of_pos (by positivity : (0 : ℝ) < k + 1)]
  let termH : ℕ → DiskHardySpace p := fun k ↦ (c k : ℂ) • monomial p (2 ^ k)
  have htermH_sum : Summable termH := Summable.of_norm (hc_sum.congr fun k ↦ by
    simp [termH, norm_smul, norm_monomial, abs_of_pos (hc_pos k)])
  let g : DiskHardySpace p := ∑' k : ℕ, termH k
  let F : ℝ → ℂ := fun t ↦
    ∑' k : ℕ, (c k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((2 ^ k : ℕ) : ℂ) * (t : ℂ))
  have hper : Function.Periodic F 1 := fun t ↦ by
    dsimp [F]; congr 1; funext k
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((2 ^ k : ℕ) : ℂ) * ((t + 1 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((2 ^ k : ℕ) : ℂ) * (t : ℂ) +
          (((2 ^ k : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let d_u : ℕ → ℝ := fun k ↦ 2 * Real.pi / ((k + 1 : ℝ) ^ 2)
  have hd_u_sum : Summable d_u := by
    have h2 := Real.summable_one_div_nat_pow.mpr one_lt_two
    have h2' : Summable (fun k : ℕ ↦ 2 * Real.pi * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
      ((summable_nat_add_iff 1).mpr h2).mul_left (2 * Real.pi)
    refine h2'.congr fun k ↦ ?_
    dsimp [d_u]; push_cast; ring
  let F_term : ℕ → ℝ → ℂ := fun k t ↦
    (c k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((2 ^ k : ℕ) : ℂ) * (t : ℂ))
  let F'_term : ℕ → ℝ → ℂ := fun k t ↦
    (c k : ℂ) * (2 * Real.pi * Complex.I * ((2 ^ k : ℕ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((2 ^ k : ℕ) : ℂ) * (t : ℂ))
  have hF_hasDeriv : ∀ k (t : ℝ), HasDerivAt (F_term k) (F'_term k t) t := fun k t ↦ by
    let α : ℂ := 2 * Real.pi * Complex.I * ((2 ^ k : ℕ) : ℂ)
    have hlin : HasDerivAt (fun x : ℝ ↦ α * (x : ℂ)) α t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
    exact ((hlin.cexp).const_mul (c k : ℂ)).congr_deriv (by dsimp [F_term, F'_term, α]; ring)
  have hF'_le : ∀ k (t : ℝ), ‖F'_term k t‖ ≤ d_u k := fun k t ↦ by
    dsimp [F'_term, d_u]
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ((2 ^ k : ℕ) : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((2 ^ k : ℕ) : ℂ) * (t : ℂ) =
          ((2 * Real.pi * ((2 ^ k : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos k).le,
      norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast,
      hexp_norm, mul_one]
    dsimp [c]; push_cast; field_simp; rfl
  have hF0 : Summable (fun k : ℕ ↦ F_term k 0) :=
    Summable.of_norm (hc_sum.congr fun k ↦ by simp [F_term, abs_of_pos (hc_pos k)])
  have hF_deriv_all : ∀ t : ℝ, HasDerivAt F (∑' k : ℕ, F'_term k t) t := fun t ↦
    hasDerivAt_tsum hd_u_sum hF_hasDeriv hF'_le hF0 t
  have hdiff : Differentiable ℝ F := fun t ↦ (hF_deriv_all t).differentiableAt
  have hcont : Continuous (deriv F) := by
    rw [show deriv F = fun t ↦ ∑' k : ℕ, F'_term k t from funext fun t ↦ (hF_deriv_all t).deriv]
    exact continuous_tsum (fun k ↦ by dsimp [F'_term]; fun_prop) hd_u_sum hF'_le
  let G : ℂ → ℂ := fun z ↦ ∑' k : ℕ, (c k : ℂ) * z ^ (2 ^ k)
  have hG_cont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1) := by
    refine continuousOn_tsum (fun k ↦ (continuous_const.mul (continuous_id.pow _)).continuousOn)
      hc_sum fun k z hz ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos k).le, norm_pow]
    exact mul_le_of_le_one_right (hc_pos k).le
      (pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz))
  have hG_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z = g z := fun z hz ↦ by
    have hmap := (evalCLM p z hz).map_tsum htermH_sum
    have hterm : ∀ k : ℕ, evalCLM p z hz (termH k) = (c k : ℂ) * z ^ (2 ^ k) := fun k ↦ by
      have h1 := (evalCLM p z hz).map_smul (c k : ℂ) (monomial p (2 ^ k))
      change evalCLM p z hz (termH k) = _ at h1
      rw [h1, evalCLM_apply, monomial_apply_of_mem _ hz, smul_eq_mul]
    calc G z = ∑' k : ℕ, evalCLM p z hz (termH k) := by
          dsimp [G]; congr 1; funext k; exact (hterm k).symm
      _ = evalCLM p z hz (∑' k : ℕ, termH k) := hmap.symm
      _ = g z := rfl
  have hb : (boundaryLp p g : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] hper.lift := by
    refine (boundaryLp_ae_eq_circle_of_continuousOn g hG_cont hG_eq).trans
      (Eventually.of_forall fun θ ↦ ?_)
    induction θ using QuotientAddGroup.induction_on with
    | H t =>
      rw [Function.Periodic.lift_coe]; dsimp [G, F]; congr 1; funext k
      rw [circleChar_coe_real, ← exp_natCast_mul]; congr 2; push_cast; ring
  have hcoeff_g : ∀ m : ℕ, taylorCoeffCLM p (2 ^ m) g = (c m : ℂ) := fun m ↦ by
    have hmap := (taylorCoeffCLM p (2 ^ m)).map_tsum htermH_sum
    have hterm : ∀ k : ℕ, taylorCoeffCLM p (2 ^ m) (termH k) = if k = m then (c m : ℂ) else 0 :=
      fun k ↦ by
        have h1 := (taylorCoeffCLM p (2 ^ m)).map_smul (c k : ℂ) (monomial p (2 ^ k))
        change taylorCoeffCLM p (2 ^ m) (termH k) = _ at h1
        rw [h1, taylorCoeffCLM_monomial, smul_eq_mul]
        by_cases hkm : k = m
        · subst hkm; simp
        · have hne : 2 ^ m ≠ 2 ^ k := fun h ↦ hkm ((Nat.pow_right_injective (by norm_num)) h).symm
          simp [hkm, hne]
    calc taylorCoeffCLM p (2 ^ m) g = ∑' k : ℕ, taylorCoeffCLM p (2 ^ m) (termH k) := hmap
      _ = (c m : ℂ) := by simp_rw [hterm, tsum_ite_eq]
  have hno_decay : ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖taylorCoeffCLM p n g‖ ≤ C / (n : ℝ) ^ 2 := by
    rintro ⟨C, hC⟩
    have h2pow_div : ∀ k : ℕ, (2 ^ k : ℝ) / ((k + 1 : ℝ) ^ 2) ≤ C := fun k ↦ by
      have hk := hC (2 ^ k) (Nat.one_le_pow k 2 (by norm_num))
      rw [hcoeff_g k, Complex.norm_real, Real.norm_of_nonneg (hc_pos k).le] at hk
      have hk' := mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ 2)
      rw [div_mul_cancel₀ _ (by positivity)] at hk'
      refine le_trans ?_ hk'; dsimp [c]; push_cast; field_simp; rfl
    have htend_inf : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      have h0 := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
      have h1 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) / (2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
        (h0.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by simp [Nat.cast_add]
      have h2 := h1.const_mul (2 : ℝ)
      rw [mul_zero] at h2
      refine h2.congr fun k ↦ ?_; rw [pow_succ (2 : ℝ) k]; field_simp
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (h2pow_div 0)
    obtain ⟨k, hk⟩ := ((tendsto_order.mp htend_inf).2 ((2 * C)⁻¹) (by positivity)).exists
    have hpos_num : 0 < ((k + 1 : ℝ) ^ 2) / (2 : ℝ) ^ k := by positivity
    have hlt : 2 * C < (2 ^ k : ℝ) / ((k + 1 : ℝ) ^ 2) := by
      rw [show (2 : ℝ) ^ k / (k + 1 : ℝ) ^ 2 = (((k + 1 : ℝ) ^ 2) / (2 : ℝ) ^ k)⁻¹ by rw [inv_div],
        ← inv_inv (2 * C)]
      exact inv_strictAnti₀ hpos_num hk
    linarith [h2pow_div k]
  refine ⟨g, F, hper, hdiff, hcont, hb, hno_decay, fun ⟨_, hlip⟩ ↦ ?_⟩
  obtain ⟨C, _, hC⟩ := exists_norm_taylorCoeffCLM_le_div_sq hper hdiff hcont hlip g hb
  exact hno_decay ⟨C, hC⟩

end WitnessesAndSharpness
end Complex.DiskHardySpace
