/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 1D Complex Disc Mean-Value Inequality and Centered Jensen Formula

Under standard Lean axioms, elementary 1D complex-disc potential theory for `C²` subharmonic
functions `h : ℂ → ℝ`:

1. **2D Laplacian `lap2D` and conformal invariance**:
   - `lap2D h z = D²h(z)(1, 1) + D²h(z)(I, I)`
   - `lap2D_holomorphic_comp`: `lap2D (h ∘ T) w = ‖deriv T w‖² * lap2D h (T w)` for `C²`
     holomorphic `T : ℂ → ℂ`.
   - `det_fderiv_real_of_hasDerivAt`: real Jacobian determinant of a holomorphic map is `‖T'‖²`.
2. **Circle mean monotonicity, 1D disc mean-value inequality, and centered Jensen formula**:
   - `discCircleMean_monotoneOn`: `r ↦ (2π)⁻¹ ∫_{-π}^π h(r e^{iθ}) dθ` is nondecreasing.
   - `disc_areaMean_le_circleMean`: `(π R²)⁻¹ ∫_{B(0, R)} h ≤ discCircleMean h R`.
   - `disc_meanValue_le`: `h z₀ ≤ (π R²)⁻¹ ∫_{B(z₀, R)} h`.
   - `disc_centered_jensen`:
     `discCircleMean h R - h 0 = (2π)⁻¹ ∫_{B(0, R)} Real.log (R / ‖w‖) * lap2D h w`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval NNReal Real

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 1: 2D Real Laplacian on `ℂ` and Conformal Invariance -/

section Laplacian2D

/-- The 2D Euclidean Laplacian `∂²h/∂x² + ∂²h/∂y²` of `h : ℂ → ℝ`, defined coordinate-freely via
the second real Fréchet derivative along `1` and `I`. -/
def lap2D (h : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ h) z 1 1 + fderiv ℝ (fderiv ℝ h) z Complex.I Complex.I

private theorem symm_bilin_add_mul_I (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hH : H 1 Complex.I = H Complex.I 1) (a : ℂ) :
    H a a + H (a * Complex.I) (a * Complex.I) =
      ‖a‖ ^ 2 * (H 1 1 + H Complex.I Complex.I) := by
  have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    apply Complex.ext <;> simp
  have haI : a * Complex.I = (-a.im) • (1 : ℂ) + a.re • Complex.I := by
    apply Complex.ext <;> simp
  have hnorm : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : H a a = a.re ^ 2 * H 1 1 + 2 * a.re * a.im * H 1 Complex.I +
      a.im ^ 2 * H Complex.I Complex.I := by
    conv_lhs => rw [ha]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hH]; ring
  have h2 : H (a * Complex.I) (a * Complex.I) = a.im ^ 2 * H 1 1 -
      2 * a.re * a.im * H 1 Complex.I + a.re ^ 2 * H Complex.I Complex.I := by
    conv_lhs => rw [haI]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hH]; ring
  rw [h1, h2, hnorm]; ring

/-- Continuity of `lap2D h` on an open set where `h` is `C²`. -/
theorem continuousOn_lap2D {U : Set ℂ} {h : ℂ → ℝ} (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) :
    ContinuousOn (lap2D h) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ h) U := hh.fderiv_of_isOpen hU (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ h)) U := h1.continuousOn_fderiv_of_isOpen hU le_rfl
  have hev (v : ℂ) : ContinuousOn (fun z ↦ fderiv ℝ (fderiv ℝ h) z v v) U :=
    (((ContinuousLinearMap.apply ℝ ℝ v).comp
      (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) v)).continuous).comp_continuousOn h2
  exact (hev 1).add (hev Complex.I)

/-- Conformal invariance of `lap2D` under `C²` holomorphic maps `T : ℂ → ℂ`:
`lap2D (h ∘ T) w = ‖deriv T w‖² * lap2D h (T w)`. -/
theorem lap2D_holomorphic_comp {h : ℂ → ℝ} {T : ℂ → ℂ} {w : ℂ}
    (hh : ContDiffAt ℝ 2 h (T w)) (hT : ContDiffAt ℂ 2 T w) :
    lap2D (h ∘ T) w = ‖deriv T w‖ ^ 2 * lap2D h (T w) := by
  have hT_r : ContDiffAt ℝ 2 T w := hT.restrict_scalars ℝ
  have hT_ev : ∀ᶠ z in 𝓝 w, ContDiffAt ℂ 2 T z := hT.eventually (by simp)
  have hh_ev : ∀ᶠ z in 𝓝 (T w), ContDiffAt ℝ 2 h z := hh.eventually (by simp)
  have hcomp_ev : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ 2 h (T z) := hT_r.continuousAt.eventually hh_ev
  have hfd_T_ev : ∀ᶠ z in 𝓝 w, ∀ v : ℂ, fderiv ℝ T z v = deriv T z * v := by
    filter_upwards [hT_ev] with z hz v
    have hdz : HasDerivAt T (deriv T z) z := (hz.differentiableAt (by norm_num)).hasDerivAt
    have hfz := hdz.hasFDerivAt.restrictScalars ℝ
    rw [hfz.fderiv]
    simp [mul_comm]
  have hfd_comp_ev : ∀ᶠ z in 𝓝 w, ∀ v : ℂ,
      fderiv ℝ (h ∘ T) z v = fderiv ℝ h (T z) (deriv T z * v) := by
    filter_upwards [hT_ev, hcomp_ev, hfd_T_ev] with z hTz hhz hTv v
    have hc := (hhz.differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((hTz.restrict_scalars ℝ).differentiableAt (by norm_num)).hasFDerivAt
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, hTv v]
  have hT'_diff : DifferentiableAt ℂ (deriv T) w := by
    have hfd1 : DifferentiableAt ℂ (fderiv ℂ T) w :=
      (hT.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have heq : deriv T = fun z ↦ fderiv ℂ T z 1 := funext fun z ↦ rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).differentiableAt.comp w hfd1
  have hD2_apply (v : ℂ) :
      fderiv ℝ (fderiv ℝ (h ∘ T)) w v v =
        fderiv ℝ (fderiv ℝ h) (T w) (deriv T w * v) (deriv T w * v) +
          fderiv ℝ h (T w) (deriv (deriv T) w * v * v) := by
    have hcomp_diff : DifferentiableAt ℝ (fderiv ℝ (h ∘ T)) w :=
      ((hh.comp w hT_r).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hlhs : HasFDerivAt (fun z ↦ fderiv ℝ (h ∘ T) z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (h ∘ T)) w)) w :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp w hcomp_diff.hasFDerivAt
    have hfh_diff : DifferentiableAt ℝ (fderiv ℝ h) (T w) :=
      (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hA : HasFDerivAt (fun z ↦ fderiv ℝ h (T z))
        ((fderiv ℝ (fderiv ℝ h) (T w)).comp (fderiv ℝ T w)) w :=
      hfh_diff.hasFDerivAt.comp w (hT_r.differentiableAt (by norm_num)).hasFDerivAt
    have hrhs_raw := hA.clm_apply
      (((ContinuousLinearMap.mul ℝ ℂ).flip v).hasFDerivAt.comp w
        (hT'_diff.hasDerivAt.hasFDerivAt.restrictScalars ℝ))
    have hev : (fun z ↦ fderiv ℝ (h ∘ T) z v) =ᶠ[𝓝 w]
        fun z ↦ fderiv ℝ h (T z) (deriv T z * v) :=
      hfd_comp_ev.mono fun z hz ↦ hz v
    have huniq := hlhs.unique (hrhs_raw.congr_of_eventuallyEq hev)
    have heval := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) huniq
    have hTv : fderiv ℝ T w v = deriv T w * v := hfd_T_ev.self_of_nhds v
    have hspan : ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv T) w)) v =
        v * deriv (deriv T) w := by
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      Function.comp_apply, hTv, hspan] at heval
    have hmul : v * deriv (deriv T) w * v = deriv (deriv T) w * v * v := by ring
    rw [hmul, add_comm] at heval
    exact heval
  have hsym : fderiv ℝ (fderiv ℝ h) (T w) 1 Complex.I =
      fderiv ℝ (fderiv ℝ h) (T w) Complex.I 1 :=
    hh.isSymmSndFDerivAt (by simp) 1 Complex.I
  unfold lap2D
  rw [hD2_apply 1, hD2_apply Complex.I]
  have hzero : fderiv ℝ h (T w) (deriv (deriv T) w * 1 * 1) +
      fderiv ℝ h (T w) (deriv (deriv T) w * Complex.I * Complex.I) = 0 := by
    rw [← map_add]
    have hc : deriv (deriv T) w * 1 * 1 + deriv (deriv T) w * Complex.I * Complex.I = 0 := by
      rw [mul_one, mul_one, mul_assoc, Complex.I_mul_I]; ring
    rw [hc, map_zero]
  have hquad := symm_bilin_add_mul_I (fderiv ℝ (fderiv ℝ h) (T w)) hsym (deriv T w)
  rw [mul_one]
  linarith

/-- Translation invariance of `lap2D`. -/
theorem lap2D_comp_add {h : ℂ → ℝ} (z₀ w : ℂ) (hh : ContDiffAt ℝ 2 h (z₀ + w)) :
    lap2D (fun u ↦ h (z₀ + u)) w = lap2D h (z₀ + w) := by
  have hT : ContDiffAt ℂ 2 (fun u : ℂ ↦ z₀ + u) w := (contDiff_const.add contDiff_id).contDiffAt
  have hd : deriv (fun u : ℂ ↦ z₀ + u) w = 1 := ((hasDerivAt_id' w).const_add z₀).deriv
  have h := lap2D_holomorphic_comp (T := fun u : ℂ ↦ z₀ + u) hh hT
  simpa only [Function.comp_def, hd, norm_one, one_pow, one_mul] using h

/-- Complex scaling formula for `lap2D`. -/
theorem lap2D_comp_mul {h : ℂ → ℝ} (c w : ℂ) (hh : ContDiffAt ℝ 2 h (c * w)) :
    lap2D (fun u ↦ h (c * u)) w = ‖c‖ ^ 2 * lap2D h (c * w) := by
  have hT : ContDiffAt ℂ 2 (fun u : ℂ ↦ c * u) w := (contDiff_const.mul contDiff_id).contDiffAt
  have hd : deriv (fun u : ℂ ↦ c * u) w = c := by
    simpa only [mul_one] using ((hasDerivAt_id' w).const_mul c).deriv
  have h := lap2D_holomorphic_comp (T := fun u : ℂ ↦ c * u) hh hT
  simpa only [Function.comp_def, hd] using h

/-- Real Jacobian determinant of a complex-differentiable map `T : ℂ → ℂ`:
`(fderiv ℝ T w).det = ‖a‖²` when `HasDerivAt T a w`. -/
theorem det_fderiv_real_of_hasDerivAt {T : ℂ → ℂ} {a w : ℂ} (hT : HasDerivAt T a w) :
    (fderiv ℝ T w).det = ‖a‖ ^ 2 := by
  have hf := hT.hasFDerivAt.restrictScalars ℝ
  rw [hf.fderiv]
  change LinearMap.det (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ :
    ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) 0 0 = a.re := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) 1 0 = a.im := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) 0 1 = -a.im := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) 1 1 = a.re := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [h00, h10, h01, h11, Complex.sq_norm, Complex.normSq_apply]
  ring

end Laplacian2D

/-! ### Part 2: Circle Mean Monotonicity, 1D Mean-Value Inequality, and Centered Jensen Formula -/

section CircleMeanAndJensen

/-- Circle average of `h : ℂ → ℝ` on the circle of radius `r` centered at `0`. -/
def discCircleMean (h : ℂ → ℝ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

@[simp]
theorem discCircleMean_zero (h : ℂ → ℝ) : discCircleMean h 0 = h 0 := by
  unfold discCircleMean
  simp only [Complex.ofReal_zero, zero_mul, intervalIntegral.integral_const, sub_neg_eq_add,
    smul_eq_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  ring

private def unitCircle (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem continuous_unitCircle : Continuous unitCircle :=
  Complex.continuous_exp.comp (Complex.ofRealCLM.continuous.mul continuous_const)

private theorem norm_unitCircle (θ : ℝ) : ‖unitCircle θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private theorem norm_ofReal_mul_unitCircle {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * unitCircle θ‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_unitCircle, mul_one, abs_of_nonneg hr]

private theorem hasDerivAt_ofReal_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u : ℂ) * c) c t := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using h

private theorem hasDerivAt_unitCircle (θ : ℝ) :
    HasDerivAt unitCircle (unitCircle θ * Complex.I) θ :=
  (hasDerivAt_ofReal_mul Complex.I θ).cexp

private theorem hasDerivAt_unitCircle_mul_I (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ unitCircle t * Complex.I) (-unitCircle θ) θ := by
  have h := (hasDerivAt_unitCircle θ).mul_const Complex.I
  simpa only [mul_assoc, Complex.I_mul_I, mul_neg_one] using h

private theorem unitCircle_neg_pi_eq : unitCircle (-Real.pi) = unitCircle Real.pi := by
  unfold unitCircle
  simp [Complex.ofReal_neg, Complex.exp_pi_mul_I, Complex.exp_neg]

private theorem polarCoord_symm_eq_unitCircle (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * unitCircle p.2 := by
  rw [Complex.polarCoord_symm_apply, unitCircle, Complex.exp_mul_I, Complex.ofReal_cos,
    Complex.ofReal_sin]

private theorem continuous_complex_polarCoord_symm : Continuous Complex.polarCoord.symm :=
  Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm

/-- Polar coordinate conversion on `Metric.ball (0 : ℂ) R`. -/
theorem integral_ball_eq_polar {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
      (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) volume) :
    ∫ w in Metric.ball (0 : ℂ) R, f w =
      ∫ r in (0 : ℝ)..R, r *
        ∫ θ in (-Real.pi)..Real.pi, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have h1 : ∫ w in Metric.ball (0 : ℂ) R, f w =
      ∫ w, (Metric.ball (0 : ℂ) R).indicator f w :=
    (integral_indicator measurableSet_ball).symm
  rw [h1, ← Complex.integral_comp_polarCoord_symm]
  have hset : polarCoord.target ∩ (Complex.polarCoord.symm ⁻¹' Metric.ball (0 : ℂ) R) =
      Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi := by
    ext ⟨r, θ⟩
    simp only [mem_inter_iff, mem_preimage, mem_ball_zero_iff, Complex.norm_polarCoord_symm,
      polarCoord_target, mem_prod, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨⟨hr, hθ⟩, hlt⟩
      exact ⟨⟨hr, by rwa [abs_of_pos hr] at hlt⟩, hθ⟩
    · rintro ⟨⟨hr, hlt⟩, hθ⟩
      exact ⟨⟨hr, hθ⟩, by rwa [abs_of_pos hr]⟩
  have hind : ∫ p in polarCoord.target, p.1 • (Metric.ball (0 : ℂ) R).indicator f
        (Complex.polarCoord.symm p) =
      ∫ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
    have hsm : (fun p : ℝ × ℝ ↦ p.1 • (Metric.ball (0 : ℂ) R).indicator f
          (Complex.polarCoord.symm p)) =
        (Complex.polarCoord.symm ⁻¹' Metric.ball (0 : ℂ) R).indicator
          (fun p : ℝ × ℝ ↦ p.1 * f (Complex.polarCoord.symm p)) := by
      funext p
      by_cases hp : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R
      · rw [indicator_of_mem hp, indicator_of_mem (mem_preimage.2 hp), smul_eq_mul]
      · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ _ from hp), smul_zero]
    rw [hsm, setIntegral_indicator (measurableSet_ball.preimage
      continuous_complex_polarCoord_symm.measurable), hset]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
    rw [polarCoord_symm_eq_unitCircle]; rfl
  rw [hind]
  have hprod : ∫ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) =
      ∫ r in Ioo 0 R, ∫ θ in Ioo (-Real.pi) Real.pi,
        r * f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    setIntegral_prod _ (by simpa only [Measure.volume_eq_prod] using hint)
  rw [hprod]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hR.le, ← integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
  rw [intervalIntegral.integral_of_le hpi, ← integral_Ioc_eq_integral_Ioo, integral_const_mul]

private theorem exists_radius_margin {U : Set ℂ} {R : ℝ} (hU : IsOpen U) (hR : 0 ≤ R)
    (hsub : closedBall (0 : ℂ) R ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (-δ) (R + δ), ∀ θ : ℝ, (r : ℂ) * unitCircle θ ∈ U := by
  have hK : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hrad : ∀ z ∈ closedBall (0 : ℂ) R, ∃ ε > 0, Metric.ball z ε ⊆ U := fun z hz ↦
    Metric.isOpen_iff.1 hU z (hsub hz)
  choose ε hε hεsub using hrad
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun z : closedBall (0 : ℂ) R ↦ Metric.ball z.val (ε z.val z.property / 2))
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (half_pos (hε z hz))⟩)
  by_cases hte : t.Nonempty
  · let δ : ℝ := t.inf' hte (fun z ↦ ε z.val z.property / 2)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hte).2 fun z _ ↦ half_pos (hε z.val z.property)
    refine ⟨δ, hδ, fun r hr θ ↦ ?_⟩
    let w : ℂ := (r : ℂ) * unitCircle θ
    have hr_lt : ‖w‖ < R + δ := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_unitCircle, mul_one]
      exact abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
    by_cases hw : ‖w‖ ≤ R
    · exact hsub (mem_closedBall_zero_iff.2 hw)
    · push Not at hw
      have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt hR hw
      let z₀ : ℂ := (R / ‖w‖) • w
      have hz₀ : z₀ ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hR hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']
      obtain ⟨p, hpt, hzp⟩ := mem_iUnion₂.1 (ht hz₀)
      have hδp : δ ≤ ε p.val p.property / 2 :=
        Finset.inf'_le (fun z : closedBall (0 : ℂ) R ↦ ε z.val z.property / 2) hpt
      have hdist : dist w z₀ < δ := by
        rw [dist_eq_norm]
        have hsub_eq : w - z₀ = (1 - R / ‖w‖) • w := by
          dsimp only [z₀]; rw [sub_smul, one_smul]
        rw [hsub_eq, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 ((div_le_one hw_pos).2 hw.le))]
        have hmul : (1 - R / ‖w‖) * ‖w‖ = ‖w‖ - R := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hw_pos.ne']
        rw [hmul]; linarith
      have hwp : w ∈ Metric.ball p.val (ε p.val p.property) := by
        rw [mem_ball] at hzp ⊢
        linarith [dist_triangle w z₀ p.val]
      exact hεsub p.val p.property hwp
  · refine ⟨1, one_pos, fun r _ θ ↦ ?_⟩
    exfalso
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR
    obtain ⟨p, hpt, _⟩ := mem_iUnion₂.1 (ht h0)
    exact hte ⟨p, hpt⟩

private theorem continuousOn_circleIntegral {s : Set ℝ} (hs : IsCompact s) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (s ×ˢ Icc (-Real.pi) Real.pi)) :
    ContinuousOn (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, F r θ) s := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨B, hB⟩ := (hs.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have heq : (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, F r θ) =
      fun r ↦ ∫ θ in Ioc (-Real.pi) Real.pi, F r θ :=
    funext fun r ↦ intervalIntegral.integral_of_le hpi
  rw [heq]
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ B) ?_ ?_
    (integrableOn_const measure_Ioc_lt_top.ne) ?_
  · intro r hr
    exact ((hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun θ hθ ↦ ⟨hr, hθ⟩).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
  · intro r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hB (r, θ) ⟨hr, Ioc_subset_Icc_self hθ⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hr, Ioc_subset_Icc_self hθ⟩

private theorem hasDerivAt_circleIntegral {s : Set ℝ} (hs : IsOpen s) {r : ℝ} (hr : r ∈ s)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ∀ t ∈ s, ContinuousOn (F t) (Icc (-Real.pi) Real.pi))
    (hF'_cont : ContinuousOn (F' r) (Icc (-Real.pi) Real.pi))
    {B : ℝ} (hB : ∀ t ∈ s, ∀ θ ∈ Icc (-Real.pi) Real.pi, ‖F' t θ‖ ≤ B)
    (hdiff : ∀ t ∈ s, ∀ θ ∈ Icc (-Real.pi) Real.pi, HasDerivAt (fun u ↦ F u θ) (F' t θ) t) :
    HasDerivAt (fun t ↦ ∫ θ in (-Real.pi)..Real.pi, F t θ)
      (∫ θ in (-Real.pi)..Real.pi, F' r θ) r := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have huIoc_sub : Ι (-Real.pi) Real.pi ⊆ Icc (-Real.pi) Real.pi := by
    rw [uIoc_of_le hpi]; exact Ioc_subset_Icc_self
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
    (hs.mem_nhds hr) ?_ ((hF_cont r hr).intervalIntegrable_of_Icc hpi) ?_ ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [hs.mem_nhds hr] with t ht
    exact ((hF_cont t ht).aestronglyMeasurable measurableSet_Icc).mono_set huIoc_sub
  · exact (hF'_cont.aestronglyMeasurable measurableSet_Icc).mono_set huIoc_sub
  · exact ae_of_all _ fun θ hθ t ht ↦ hB t ht θ (huIoc_sub hθ)
  · exact ae_of_all _ fun θ hθ t ht ↦ hdiff t ht θ (huIoc_sub hθ)

private theorem radial_identity_polar {U : Set ℂ} {h : ℂ → ℝ} {R : ℝ}
    (hU : IsOpen U) (hR : 0 ≤ R) (hsub : closedBall (0 : ℂ) R ⊆ U) (hh : ContDiffOn ℝ 2 h U) :
    let N : ℝ → ℝ := fun r ↦
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ)
    (∀ r ∈ Icc 0 R, HasDerivAt (discCircleMean h) (N r) r) ∧
    (∀ r ∈ Icc 0 R, HasDerivAt (fun t : ℝ ↦ t * N t)
      ((2 * Real.pi)⁻¹ * r * ∫ θ in (-Real.pi)..Real.pi, lap2D h ((r : ℂ) * unitCircle θ)) r) := by
  intro N
  obtain ⟨δ, hδ, hδ_mem⟩ := exists_radius_margin hU hR hsub
  let s : Set ℝ := Ioo (-δ / 2) (R + δ / 2)
  have hs_open : IsOpen s := isOpen_Ioo
  have hIcc_sub : Icc 0 R ⊆ s := fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hcb_sub : ∀ r ∈ Icc (-δ / 2) (R + δ / 2), ∀ θ : ℝ, (r : ℂ) * unitCircle θ ∈ U :=
    fun r hr θ ↦ hδ_mem r ⟨by linarith [hr.1], by linarith [hr.2]⟩ θ
  have hK_img : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * unitCircle p.2)
      (Icc (-δ / 2) (R + δ / 2) ×ˢ Icc (-Real.pi) Real.pi) :=
    ((Complex.ofRealCLM.continuous.comp continuous_fst).mul
      (continuous_unitCircle.comp continuous_snd)).continuousOn
  have hK_maps : MapsTo (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * unitCircle p.2)
      (Icc (-δ / 2) (R + δ / 2) ×ˢ Icc (-Real.pi) Real.pi) U :=
    fun p hp ↦ hcb_sub p.1 hp.1 p.2
  have hfd1_cont : ContinuousOn (fderiv ℝ h) U := hh.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ h)) U :=
    (hh.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have hF1_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ h ((p.1 : ℂ) * unitCircle p.2) (unitCircle p.2))
      (Icc (-δ / 2) (R + δ / 2) ×ˢ Icc (-Real.pi) Real.pi) :=
    (hfd1_cont.comp hK_img hK_maps).clm_apply
      (continuous_unitCircle.comp continuous_snd).continuousOn
  have hF2_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ h ((p.1 : ℂ) * unitCircle p.2) (unitCircle p.2) +
        p.1 * fderiv ℝ (fderiv ℝ h) ((p.1 : ℂ) * unitCircle p.2) (unitCircle p.2) (unitCircle p.2))
      (Icc (-δ / 2) (R + δ / 2) ×ˢ Icc (-Real.pi) Real.pi) :=
    hF1_cont.add (continuousOn_fst.mul
      (((hfd2_cont.comp hK_img hK_maps).clm_apply
        (continuous_unitCircle.comp continuous_snd).continuousOn).clm_apply
        (continuous_unitCircle.comp continuous_snd).continuousOn))
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF1_cont
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF2_cont
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  constructor
  · intro r hr
    have hder := hasDerivAt_circleIntegral hs_open (hIcc_sub hr)
      (F := fun t θ ↦ h ((t : ℂ) * unitCircle θ))
      (F' := fun t θ ↦ fderiv ℝ h ((t : ℂ) * unitCircle θ) (unitCircle θ))
      (fun t ht ↦ hh.continuousOn.comp (continuous_const.mul continuous_unitCircle).continuousOn
        (fun θ _ ↦ hcb_sub t ⟨ht.1.le, ht.2.le⟩ θ))
      (hF1_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ ↦ ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hθ⟩))
      (fun t ht θ hθ ↦ hB₁ (t, θ) ⟨⟨ht.1.le, ht.2.le⟩, hθ⟩)
      (fun t ht θ _ ↦ by
        have htu : (t : ℂ) * unitCircle θ ∈ U := hcb_sub t ⟨ht.1.le, ht.2.le⟩ θ
        have hhd := ((hh.contDiffAt (hU.mem_nhds htu)).differentiableAt (by norm_num)).hasFDerivAt
        exact hhd.comp_hasDerivAt t (hasDerivAt_ofReal_mul (unitCircle θ) t))
    exact hder.const_mul (2 * Real.pi)⁻¹
  · intro r hr
    have hder := hasDerivAt_circleIntegral hs_open (hIcc_sub hr)
      (F := fun t θ ↦ t * fderiv ℝ h ((t : ℂ) * unitCircle θ) (unitCircle θ))
      (F' := fun t θ ↦ fderiv ℝ h ((t : ℂ) * unitCircle θ) (unitCircle θ) +
        t * fderiv ℝ (fderiv ℝ h) ((t : ℂ) * unitCircle θ) (unitCircle θ) (unitCircle θ))
      (fun t ht ↦ continuousOn_const.mul (hF1_cont.comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ ↦ ⟨⟨ht.1.le, ht.2.le⟩, hθ⟩)))
      (hF2_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ ↦ ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hθ⟩))
      (fun t ht θ hθ ↦ hB₂ (t, θ) ⟨⟨ht.1.le, ht.2.le⟩, hθ⟩)
      (fun t ht θ _ ↦ by
        have htu : (t : ℂ) * unitCircle θ ∈ U := hcb_sub t ⟨ht.1.le, ht.2.le⟩ θ
        have hfd1_diff : DifferentiableAt ℝ (fderiv ℝ h) ((t : ℂ) * unitCircle θ) :=
          ((hh.fderiv_of_isOpen hU (by norm_num)).contDiffAt
            (hU.mem_nhds htu)).differentiableAt one_ne_zero
        have hcomp : HasDerivAt (fun u : ℝ ↦ fderiv ℝ h ((u : ℂ) * unitCircle θ) (unitCircle θ))
            (fderiv ℝ (fderiv ℝ h) ((t : ℂ) * unitCircle θ) (unitCircle θ) (unitCircle θ)) t := by
          have h1 :=
            hfd1_diff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ofReal_mul (unitCircle θ) t)
          exact (ContinuousLinearMap.apply ℝ ℝ (unitCircle θ)).hasFDerivAt.comp_hasDerivAt t h1
        convert (hasDerivAt_id' t).mul hcomp using 1
        ring)
    have hfun : (fun t : ℝ ↦ t * N t) =
        fun t : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          t * fderiv ℝ h ((t : ℂ) * unitCircle θ) (unitCircle θ) := by
      funext t
      dsimp only [N]
      rw [intervalIntegral.integral_const_mul]; ring
    rw [hfun]
    have hθ_deriv (θ : ℝ) :
        HasDerivAt (fun φ : ℝ ↦ fderiv ℝ h ((r : ℂ) * unitCircle φ) (unitCircle φ * Complex.I))
          (r * fderiv ℝ (fderiv ℝ h) ((r : ℂ) * unitCircle θ)
              (unitCircle θ * Complex.I) (unitCircle θ * Complex.I) -
            fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ)) θ := by
      have hru : (r : ℂ) * unitCircle θ ∈ U := hcb_sub r ⟨by linarith [hr.1], by linarith [hr.2]⟩ θ
      have hfd1_diff : DifferentiableAt ℝ (fderiv ℝ h) ((r : ℂ) * unitCircle θ) :=
        ((hh.fderiv_of_isOpen hU (by norm_num)).contDiffAt
          (hU.mem_nhds hru)).differentiableAt one_ne_zero
      have hcurve : HasDerivAt (fun φ : ℝ ↦ (r : ℂ) * unitCircle φ)
          ((r : ℂ) * (unitCircle θ * Complex.I)) θ :=
        (hasDerivAt_unitCircle θ).const_mul (r : ℂ)
      have hA : HasDerivAt (fun φ : ℝ ↦ fderiv ℝ h ((r : ℂ) * unitCircle φ))
          (fderiv ℝ (fderiv ℝ h) ((r : ℂ) * unitCircle θ)
            ((r : ℂ) * (unitCircle θ * Complex.I))) θ :=
        hfd1_diff.hasFDerivAt.comp_hasDerivAt θ hcurve
      have hclm := hA.clm_apply (hasDerivAt_unitCircle_mul_I θ)
      have hsmul : (r : ℂ) * (unitCircle θ * Complex.I) = r • (unitCircle θ * Complex.I) := by
        simp [Complex.real_smul]
      rw [hsmul, map_smul, smul_apply, smul_eq_mul, map_neg] at hclm
      simpa only [sub_eq_add_neg] using hclm
    have hθ_cont : ContinuousOn (fun θ : ℝ ↦
        r * fderiv ℝ (fderiv ℝ h) ((r : ℂ) * unitCircle θ)
            (unitCircle θ * Complex.I) (unitCircle θ * Complex.I) -
          fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ)) (Icc (-Real.pi) Real.pi) := by
      have hrm : MapsTo (fun θ : ℝ ↦ (r : ℂ) * unitCircle θ) (Icc (-Real.pi) Real.pi) U :=
        fun θ _ ↦ hcb_sub r ⟨by linarith [hr.1], by linarith [hr.2]⟩ θ
      have hrc : ContinuousOn (fun θ : ℝ ↦ (r : ℂ) * unitCircle θ) (Icc (-Real.pi) Real.pi) :=
        (continuous_const.mul continuous_unitCircle).continuousOn
      have huI : ContinuousOn (fun θ : ℝ ↦ unitCircle θ * Complex.I) (Icc (-Real.pi) Real.pi) :=
        (continuous_unitCircle.mul continuous_const).continuousOn
      exact (continuousOn_const.mul
        (((hfd2_cont.comp hrc hrm).clm_apply huI).clm_apply huI)).sub
        ((hfd1_cont.comp hrc hrm).clm_apply continuous_unitCircle.continuousOn)
    have hθ_zero : ∫ θ in (-Real.pi)..Real.pi,
        (r * fderiv ℝ (fderiv ℝ h) ((r : ℂ) * unitCircle θ)
            (unitCircle θ * Complex.I) (unitCircle θ * Complex.I) -
          fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hθ_deriv θ)
        (hθ_cont.intervalIntegrable_of_Icc hpi), unitCircle_neg_pi_eq, sub_self]
    have hF2_int : IntervalIntegrable (fun θ ↦
        fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ) +
          r * fderiv ℝ (fderiv ℝ h) ((r : ℂ) * unitCircle θ) (unitCircle θ) (unitCircle θ))
        volume (-Real.pi) Real.pi :=
      (hF2_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ ↦ ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hθ⟩)).intervalIntegrable_of_Icc hpi
    have hsum_eq : ∫ θ in (-Real.pi)..Real.pi,
        (fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ) +
          r * fderiv ℝ (fderiv ℝ h) ((r : ℂ) * unitCircle θ) (unitCircle θ) (unitCircle θ)) =
        r * ∫ θ in (-Real.pi)..Real.pi, lap2D h ((r : ℂ) * unitCircle θ) := by
      have hadd := intervalIntegral.integral_add hF2_int (hθ_cont.intervalIntegrable_of_Icc hpi)
      rw [hθ_zero, add_zero] at hadd
      rw [← hadd, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hru : (r : ℂ) * unitCircle θ ∈ U :=
        hcb_sub r ⟨by linarith [hr.1], by linarith [hr.2]⟩ θ
      have hsym := (hh.contDiffAt (hU.mem_nhds hru)).isSymmSndFDerivAt (by simp) 1 Complex.I
      have hq := symm_bilin_add_mul_I (fderiv ℝ (fderiv ℝ h) ((r : ℂ) * unitCircle θ)) hsym
        (unitCircle θ)
      rw [norm_unitCircle, one_pow, one_mul] at hq
      have hring : fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ) +
            r * fderiv ℝ (fderiv ℝ h) ((r : ℂ) * unitCircle θ) (unitCircle θ) (unitCircle θ) +
          (r * fderiv ℝ (fderiv ℝ h) ((r : ℂ) * unitCircle θ)
              (unitCircle θ * Complex.I) (unitCircle θ * Complex.I) -
            fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ)) =
          r * (fderiv ℝ (fderiv ℝ h) ((r : ℂ) * unitCircle θ) (unitCircle θ) (unitCircle θ) +
            fderiv ℝ (fderiv ℝ h) ((r : ℂ) * unitCircle θ)
              (unitCircle θ * Complex.I) (unitCircle θ * Complex.I)) := by ring
      rw [hring, hq]; rfl
    have hfinal := hder.const_mul (2 * Real.pi)⁻¹
    rw [hsum_eq, ← mul_assoc] at hfinal
    exact hfinal

/-- For a `C²` subharmonic function `h : ℂ → ℝ` on an open set containing `closedBall 0 R`,
the circle mean `r ↦ discCircleMean h r` is nondecreasing on `[0, R]`. -/
theorem discCircleMean_monotoneOn {U : Set ℂ} {h : ℂ → ℝ} {R : ℝ}
    (hU : IsOpen U) (hR : 0 ≤ R) (hsub : closedBall (0 : ℂ) R ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hΔ : ∀ z ∈ closedBall (0 : ℂ) R, 0 ≤ lap2D h z) :
    MonotoneOn (discCircleMean h) (Icc 0 R) := by
  have ⟨hM', hN'⟩ := radial_identity_polar hU hR hsub hh
  set N : ℝ → ℝ := fun r ↦
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hL_nn : ∀ t ∈ Icc 0 R, 0 ≤ (2 * Real.pi)⁻¹ * t *
      ∫ θ in (-Real.pi)..Real.pi, lap2D h ((t : ℂ) * unitCircle θ) := fun t ht ↦ by
    refine mul_nonneg (by positivity [ht.1]) ?_
    exact intervalIntegral.integral_nonneg hpi fun θ _ ↦
      hΔ _ (mem_closedBall_zero_iff.2 (by rw [norm_ofReal_mul_unitCircle ht.1]; exact ht.2))
  have htN_mono : MonotoneOn (fun t ↦ t * N t) (Icc 0 R) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
      (fun t ht ↦ (hN' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hN' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hN' t (interior_subset ht)).deriv]; exact hL_nn t (interior_subset ht))
  have hN_nn : ∀ t ∈ Ioo 0 R, 0 ≤ N t := fun t ht ↦ by
    have h0 : (0 : ℝ) * N 0 ≤ t * N t := htN_mono ⟨le_rfl, hR⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
    rw [zero_mul] at h0; nlinarith [ht.1]
  exact monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
    (fun r hr ↦ (hM' r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hM' r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [(hM' r (interior_subset hr)).deriv]
      rw [interior_Icc] at hr
      exact hN_nn r hr)

private theorem integral_ball_eq_two_pi_mul_circleMean {U : Set ℂ} {h : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) (hsub : closedBall (0 : ℂ) R ⊆ U) (hh : ContinuousOn h U) :
    ∫ w in Metric.ball (0 : ℂ) R, h w =
      (2 * Real.pi) * ∫ r in (0 : ℝ)..R, r * discCircleMean h r := by
  have hpol_cont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * h ((p.1 : ℂ) * unitCircle p.2))
      (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) :=
    continuousOn_fst.mul (hh.comp
      ((Complex.ofRealCLM.continuous.comp continuous_fst).mul
        (continuous_unitCircle.comp continuous_snd)).continuousOn fun p hp ↦ hsub <|
          mem_closedBall_zero_iff.2 (by rw [norm_ofReal_mul_unitCircle hp.1.1]; exact hp.1.2))
  have hpol_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 * h ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
      (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) volume :=
    (hpol_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [integral_ball_eq_polar hR hpol_int, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  unfold discCircleMean
  set I := ∫ θ in (-Real.pi)..Real.pi, h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  field_simp [hpi]

/-- Area average is bounded above by the boundary circle average for a `C²` subharmonic function
on `closedBall 0 R`. -/
theorem disc_areaMean_le_circleMean {U : Set ℂ} {h : ℂ → ℝ} {R : ℝ}
    (hU : IsOpen U) (hR : 0 < R) (hsub : closedBall (0 : ℂ) R ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hΔ : ∀ z ∈ closedBall (0 : ℂ) R, 0 ≤ lap2D h z) :
    (Real.pi * R ^ 2)⁻¹ * ∫ w in Metric.ball (0 : ℂ) R, h w ≤ discCircleMean h R := by
  have hmono := discCircleMean_monotoneOn hU hR.le hsub hh hΔ
  rw [integral_ball_eq_two_pi_mul_circleMean hR hsub hh.continuousOn]
  have hM_cont : ContinuousOn (discCircleMean h) (Icc 0 R) := by
    have ⟨hM', _⟩ := radial_identity_polar hU hR.le hsub hh
    exact fun r hr ↦ (hM' r hr).continuousAt.continuousWithinAt
  have hle : ∫ r in (0 : ℝ)..R, r * discCircleMean h r ≤
      ∫ r in (0 : ℝ)..R, r * discCircleMean h R :=
    intervalIntegral.integral_mono_on hR.le
      ((continuousOn_id.mul hM_cont).intervalIntegrable_of_Icc hR.le)
      ((continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc hR.le)
      fun r hr ↦ mul_le_mul_of_nonneg_left (hmono hr ⟨hR.le, le_rfl⟩ hr.2) hr.1
  have hr_int : ∫ r in (0 : ℝ)..R, r * discCircleMean h R = (R ^ 2 / 2) * discCircleMean h R := by
    rw [intervalIntegral.integral_mul_const, integral_id, zero_pow two_ne_zero, sub_zero]
  rw [hr_int] at hle
  calc (Real.pi * R ^ 2)⁻¹ * ((2 * Real.pi) * ∫ r in (0 : ℝ)..R, r * discCircleMean h r)
      ≤ (Real.pi * R ^ 2)⁻¹ * ((2 * Real.pi) * ((R ^ 2 / 2) * discCircleMean h R)) := by gcongr
    _ = discCircleMean h R := by field_simp [Real.pi_ne_zero, hR.ne']

/-- **1D complex disc mean-value inequality at `0`**:
`h 0 ≤ (π R²)⁻¹ ∫_{B(0, R)} h`. -/
theorem disc_meanValue_le_zero {U : Set ℂ} {h : ℂ → ℝ} {R : ℝ}
    (hU : IsOpen U) (hR : 0 < R) (hsub : closedBall (0 : ℂ) R ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hΔ : ∀ z ∈ closedBall (0 : ℂ) R, 0 ≤ lap2D h z) :
    h 0 ≤ (Real.pi * R ^ 2)⁻¹ * ∫ w in Metric.ball (0 : ℂ) R, h w := by
  have hmono := discCircleMean_monotoneOn hU hR.le hsub hh hΔ
  rw [integral_ball_eq_two_pi_mul_circleMean hR hsub hh.continuousOn]
  have hM_cont : ContinuousOn (discCircleMean h) (Icc 0 R) := by
    have ⟨hM', _⟩ := radial_identity_polar hU hR.le hsub hh
    exact fun r hr ↦ (hM' r hr).continuousAt.continuousWithinAt
  have hle : ∫ r in (0 : ℝ)..R, r * h 0 ≤ ∫ r in (0 : ℝ)..R, r * discCircleMean h r :=
    intervalIntegral.integral_mono_on hR.le
      ((continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc hR.le)
      ((continuousOn_id.mul hM_cont).intervalIntegrable_of_Icc hR.le)
      fun r hr ↦ mul_le_mul_of_nonneg_left
        ((discCircleMean_zero h).symm ▸ hmono ⟨le_rfl, hR.le⟩ hr hr.1) hr.1
  have hr_int : ∫ r in (0 : ℝ)..R, r * h 0 = (R ^ 2 / 2) * h 0 := by
    rw [intervalIntegral.integral_mul_const, integral_id, zero_pow two_ne_zero, sub_zero]
  rw [hr_int] at hle
  calc h 0 = (Real.pi * R ^ 2)⁻¹ * ((2 * Real.pi) * ((R ^ 2 / 2) * h 0)) := by
        field_simp [Real.pi_ne_zero, hR.ne']
    _ ≤ (Real.pi * R ^ 2)⁻¹ * ((2 * Real.pi) * ∫ r in (0 : ℝ)..R, r * discCircleMean h r) := by
        gcongr

/-- **1D complex disc mean-value inequality at any center `z₀ : ℂ`**:
`h z₀ ≤ (π R²)⁻¹ ∫_{B(z₀, R)} h`. -/
theorem disc_meanValue_le {U : Set ℂ} {h : ℂ → ℝ} {z₀ : ℂ} {R : ℝ}
    (hU : IsOpen U) (hR : 0 < R) (hsub : closedBall z₀ R ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hΔ : ∀ z ∈ closedBall z₀ R, 0 ≤ lap2D h z) :
    h z₀ ≤ (Real.pi * R ^ 2)⁻¹ * ∫ w in Metric.ball z₀ R, h w := by
  let U' : Set ℂ := (fun u : ℂ ↦ z₀ + u) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const.add continuous_id)
  have hsub' : closedBall (0 : ℂ) R ⊆ U' := fun u hu ↦ hsub <| by
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using
      mem_closedBall_zero_iff.1 hu
  have hh' : ContDiffOn ℝ 2 (fun u ↦ h (z₀ + u)) U' :=
    hh.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have hΔ' : ∀ u ∈ closedBall (0 : ℂ) R, 0 ≤ lap2D (fun w ↦ h (z₀ + w)) u := fun u hu ↦ by
    have hmem : z₀ + u ∈ closedBall z₀ R := by
      simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using
        mem_closedBall_zero_iff.1 hu
    rw [lap2D_comp_add z₀ u (hh.contDiffAt (hU.mem_nhds (hsub hmem)))]
    exact hΔ _ hmem
  have h0 := disc_meanValue_le_zero hU' hR hsub' hh' hΔ'
  have hshift : ∫ w in Metric.ball (0 : ℂ) R, h (z₀ + w) = ∫ w in Metric.ball z₀ R, h w := by
    have h1 := MeasureTheory.integral_add_left_eq_self
      (fun w : ℂ ↦ (Metric.ball z₀ R).indicator h w) z₀ (μ := volume)
    have hpre : (fun w ↦ (Metric.ball z₀ R).indicator h (z₀ + w)) =
        (Metric.ball (0 : ℂ) R).indicator (fun w ↦ h (z₀ + w)) := by
      funext w
      by_cases hw : w ∈ Metric.ball (0 : ℂ) R
      · have hw' : z₀ + w ∈ Metric.ball z₀ R := by
          simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using mem_ball_zero_iff.1 hw
        rw [indicator_of_mem hw', indicator_of_mem hw]
      · have hw' : z₀ + w ∉ Metric.ball z₀ R := by
          simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using
            (mt mem_ball_zero_iff.2 hw)
        rw [indicator_of_notMem hw', indicator_of_notMem hw]
    rw [hpre, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at h1
    exact h1
  simpa only [add_zero, hshift] using h0

/-- **Centered Jensen formula on `B(0, R)`**:
`discCircleMean h R - h 0 = (2π)⁻¹ ∫_{B(0, R)} Real.log (R / ‖w‖) * lap2D h w`. -/
theorem disc_centered_jensen {U : Set ℂ} {h : ℂ → ℝ} {R : ℝ}
    (hU : IsOpen U) (hR : 0 < R) (hsub : closedBall (0 : ℂ) R ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hΔ : ∀ z ∈ closedBall (0 : ℂ) R, 0 ≤ lap2D h z) :
    discCircleMean h R - h 0 =
      (2 * Real.pi)⁻¹ * ∫ w in Metric.ball (0 : ℂ) R, Real.log (R / ‖w‖) * lap2D h w := by
  have ⟨hM', hN'⟩ := radial_identity_polar hU hR.le hsub hh
  set N : ℝ → ℝ := fun r ↦
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ)
  set L : ℝ → ℝ := fun t ↦ ∫ θ in (-Real.pi)..Real.pi, lap2D h ((t : ℂ) * unitCircle θ)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hlap_cont : ContinuousOn (lap2D h) (closedBall (0 : ℂ) R) :=
    (continuousOn_lap2D hU hh).mono hsub
  obtain ⟨ML, hML⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hlap_cont
  set ML' : ℝ := max ML 0
  have hML'_nn : 0 ≤ ML' := le_max_right ML 0
  have hlap_le (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) : lap2D h z ≤ ML' := by
    have h1 : |lap2D h z| ≤ ML := by simpa only [Real.norm_eq_abs] using hML z hz
    exact (le_abs_self _).trans (h1.trans (le_max_left ML 0))
  have hL_cont : ContinuousOn L (Icc 0 R) :=
    continuousOn_circleIntegral isCompact_Icc <|
      hlap_cont.comp ((Complex.ofRealCLM.continuous.comp continuous_fst).mul
        (continuous_unitCircle.comp continuous_snd)).continuousOn fun p hp ↦
          mem_closedBall_zero_iff.2 (by
            change ‖(p.1 : ℂ) * unitCircle p.2‖ ≤ R
            rw [norm_ofReal_mul_unitCircle hp.1.1]; exact hp.1.2)
  have hL_nn (t : ℝ) (ht : t ∈ Icc 0 R) : 0 ≤ L t :=
    intervalIntegral.integral_nonneg hpi fun θ _ ↦
      hΔ _ (mem_closedBall_zero_iff.2 (by rw [norm_ofReal_mul_unitCircle ht.1]; exact ht.2))
  have hL_le (t : ℝ) (ht : t ∈ Icc 0 R) : L t ≤ 2 * Real.pi * ML' := by
    calc L t ≤ ∫ _θ in (-Real.pi)..Real.pi, ML' :=
          intervalIntegral.integral_mono_on hpi
            ((hlap_cont.comp (continuous_const.mul continuous_unitCircle).continuousOn fun θ _ ↦
              mem_closedBall_zero_iff.2 (by
                change ‖(t : ℂ) * unitCircle θ‖ ≤ R
                rw [norm_ofReal_mul_unitCircle ht.1]; exact ht.2)
              ).intervalIntegrable_of_Icc hpi)
            intervalIntegrable_const fun θ _ ↦
              hlap_le _ (mem_closedBall_zero_iff.2
                (by rw [norm_ofReal_mul_unitCircle ht.1]; exact ht.2))
      _ = 2 * Real.pi * ML' := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hN_formula (s : ℝ) (hs : s ∈ Ioc 0 R) :
      N s = (2 * Real.pi)⁻¹ * s⁻¹ * ∫ t in (0 : ℝ)..s, t * L t := by
    have hftc : s * N s - 0 * N 0 = ∫ t in (0 : ℝ)..s, (2 * Real.pi)⁻¹ * t * L t := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ t * N t)
        (fun t ht ↦ ?_) ?_).symm
      · rw [uIcc_of_le hs.1.le] at ht
        exact hN' t ⟨ht.1, ht.2.trans hs.2⟩
      · exact ((continuousOn_const.mul continuousOn_id).mul
          (hL_cont.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1.le
    rw [zero_mul, sub_zero] at hftc
    have hpull : ∫ t in (0 : ℝ)..s, (2 * Real.pi)⁻¹ * t * L t =
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..s, t * L t := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
    rw [hpull] at hftc
    calc N s = s⁻¹ * (s * N s) := by field_simp [hs.1.ne']
      _ = s⁻¹ * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..s, t * L t) := by rw [hftc]
      _ = (2 * Real.pi)⁻¹ * s⁻¹ * ∫ t in (0 : ℝ)..s, t * L t := by ring
  have hN_cont : ContinuousOn N (Icc 0 R) :=
    continuousOn_const.mul <| continuousOn_circleIntegral isCompact_Icc <|
      ((hh.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp
        ((Complex.ofRealCLM.continuous.comp continuous_fst).mul
          (continuous_unitCircle.comp continuous_snd)).continuousOn fun p hp ↦ hsub <|
            mem_closedBall_zero_iff.2 (by
              change ‖(p.1 : ℂ) * unitCircle p.2‖ ≤ R
              rw [norm_ofReal_mul_unitCircle hp.1.1]; exact hp.1.2)
        ).clm_apply (continuous_unitCircle.comp continuous_snd).continuousOn
  have htlog_le (t : ℝ) (ht0 : 0 < t) (htR : t ≤ R) :
      0 ≤ t * Real.log (R / t) ∧ t * Real.log (R / t) ≤ R := by
    have hlog_nn : 0 ≤ Real.log (R / t) := Real.log_nonneg ((one_le_div ht0).2 htR)
    have hlog_le : Real.log (R / t) ≤ R / t :=
      (Real.log_le_sub_one_of_pos (div_pos hR ht0)).trans (by linarith)
    refine ⟨mul_nonneg ht0.le hlog_nn, ?_⟩
    calc t * Real.log (R / t) ≤ t * (R / t) := mul_le_mul_of_nonneg_left hlog_le ht0.le
      _ = R := mul_div_cancel₀ R ht0.ne'
  have hF_int : IntervalIntegrable (fun t : ℝ ↦ Real.log (R / t) * t * L t) volume 0 R := by
    have hcont_ioo : ContinuousOn (fun t : ℝ ↦ Real.log (R / t) * t * L t) (Ioo 0 R) := by
      have hdiv : ContinuousOn (fun t : ℝ ↦ R / t) (Ioo 0 R) :=
        continuousOn_const.div continuousOn_id fun t ht ↦ ht.1.ne'
      have hlog : ContinuousOn (fun t : ℝ ↦ Real.log (R / t)) (Ioo 0 R) :=
        Real.continuousOn_log.comp hdiv fun t ht ↦ (div_pos hR ht.1).ne'
      exact (hlog.mul continuousOn_id).mul (hL_cont.mono Ioo_subset_Icc_self)
    have hint_ioo : IntegrableOn (fun t : ℝ ↦ Real.log (R / t) * t * L t) (Ioo 0 R) volume := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        (hcont_ioo.aestronglyMeasurable measurableSet_Ioo) (R * (2 * Real.pi * ML')) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1 := htlog_le t ht.1 ht.2.le
      have h2 := hL_nn t ⟨ht.1.le, ht.2.le⟩
      have h3 := hL_le t ⟨ht.1.le, ht.2.le⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        rw [show Real.log (R / t) * t = t * Real.log (R / t) by ring]; exact mul_nonneg h1.1 h2)]
      calc Real.log (R / t) * t * L t = (t * Real.log (R / t)) * L t := by ring
        _ ≤ R * (2 * Real.pi * ML') := mul_le_mul h1.2 h3 h2 hR.le
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
    exact hint_ioo
  have heps_eq (ε : ℝ) (hε0 : 0 < ε) (hεR : ε < R) :
      discCircleMean h R - discCircleMean h ε =
        (2 * Real.pi)⁻¹ * ((Real.log (R / ε) * ∫ t in (0 : ℝ)..ε, t * L t) +
          ∫ t in ε..R, Real.log (R / t) * t * L t) := by
    have hftc : discCircleMean h R - discCircleMean h ε = ∫ s in ε..R, N s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hM' s (by
          rw [uIcc_of_le hεR.le] at hs; exact ⟨hε0.le.trans hs.1, hs.2⟩))
        ((hN_cont.mono (Icc_subset_Icc_left hε0.le)).intervalIntegrable_of_Icc hεR.le)).symm
    rw [hftc]
    have hN_int : ∫ s in ε..R, N s =
        (2 * Real.pi)⁻¹ * ∫ s in ε..R, s⁻¹ * ∫ t in (0 : ℝ)..s, t * L t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hεR.le] at hs
      rw [hN_formula s ⟨lt_of_lt_of_le hε0 hs.1, hs.2⟩, mul_assoc]
    rw [hN_int]
    congr 1
    let g : ℝ → ℝ → ℝ := fun s t ↦ if t ≤ s then s⁻¹ * (t * L t) else 0
    have hbox_meas : MeasurableSet (Ioc ε R ×ˢ Ioc 0 R) := measurableSet_Ioc.prod measurableSet_Ioc
    have hg_int : Integrable (Function.uncurry g)
        ((volume.restrict (Ioc ε R)).prod (volume.restrict (Ioc 0 R))) := by
      rw [Measure.prod_restrict]
      have hmeas_g : AEStronglyMeasurable (Function.uncurry g)
          (volume.restrict (Ioc ε R ×ˢ Ioc 0 R)) := by
        have hinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1⁻¹) (Ioc ε R ×ˢ Ioc 0 R) :=
          continuousOn_fst.inv₀ fun p hp ↦ (hε0.trans hp.1.1).ne'
        have hcont_f : ContinuousOn (fun p : ℝ × ℝ ↦ p.1⁻¹ * (p.2 * L p.2))
            (Ioc ε R ×ˢ Ioc 0 R) :=
          hinv_cont.mul (continuousOn_snd.mul (hL_cont.comp continuousOn_snd
            fun p hp ↦ ⟨hp.2.1.le, hp.2.2⟩))
        have htri : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
          (isClosed_le continuous_snd continuous_fst).measurableSet
        exact ((hcont_f.aestronglyMeasurable hbox_meas).indicator htri).congr
          (ae_of_all _ fun p ↦ by
          by_cases hle : p.2 ≤ p.1
          · simp [Function.uncurry, g, indicator_of_mem, hle]
          · simp [Function.uncurry, g, indicator_of_notMem, hle])
      have hbox_lt : (volume.prod volume) (Ioc ε R ×ˢ Ioc 0 R) < ⊤ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
      refine IntegrableOn.of_bound hbox_lt hmeas_g (ε⁻¹ * (R * (2 * Real.pi * ML'))) ?_
      filter_upwards [ae_restrict_mem hbox_meas] with p hp
      dsimp only [Function.uncurry, g]
      split_ifs with hle
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (hε0.trans hp.1.1).le)
          (mul_nonneg hp.2.1.le (hL_nn p.2 ⟨hp.2.1.le, hp.2.2⟩)))]
        have hinv : p.1⁻¹ ≤ ε⁻¹ := inv_anti₀ hε0 hp.1.1.le
        have hprod : p.2 * L p.2 ≤ R * (2 * Real.pi * ML') :=
          mul_le_mul hp.2.2 (hL_le p.2 ⟨hp.2.1.le, hp.2.2⟩)
            (hL_nn p.2 ⟨hp.2.1.le, hp.2.2⟩) hR.le
        exact mul_le_mul hinv hprod (mul_nonneg hp.2.1.le (hL_nn p.2 ⟨hp.2.1.le, hp.2.2⟩))
          (inv_nonneg.2 hε0.le)
      · rw [norm_zero]; positivity
    have hswap := MeasureTheory.integral_integral_swap hg_int
    have hlhs : ∫ s in ε..R, s⁻¹ * ∫ t in (0 : ℝ)..s, t * L t =
        ∫ s in Ioc ε R, ∫ t in Ioc 0 R, g s t := by
      rw [intervalIntegral.integral_of_le hεR.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hs0 : 0 ≤ s := (hε0.trans hs.1).le
      rw [intervalIntegral.integral_of_le hs0, ← integral_const_mul]
      have heq_on : ∀ t ∈ Ioc 0 R, g s t =
          (Ioc 0 s).indicator (fun t ↦ s⁻¹ * (t * L t)) t := fun t ht ↦ by
        by_cases hts : t ≤ s
        · have hmem : t ∈ Ioc 0 s := ⟨ht.1, hts⟩
          rw [indicator_of_mem hmem]; simp [g, hts]
        · have hnot : t ∉ Ioc 0 s := fun h ↦ hts h.2
          rw [indicator_of_notMem hnot]; simp [g, hts]
      rw [setIntegral_congr_fun measurableSet_Ioc heq_on,
        setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.2 (Ioc_subset_Ioc_right hs.2)]
    have hrhs : ∫ t in Ioc 0 R, ∫ s in Ioc ε R, g s t =
        (Real.log (R / ε) * ∫ t in (0 : ℝ)..ε, t * L t) +
          ∫ t in ε..R, Real.log (R / t) * t * L t := by
      have hsplit : Ioc 0 R = Ioc 0 ε ∪ Ioc ε R := (Ioc_union_Ioc_eq_Ioc hε0.le hεR.le).symm
      have hdisj : Disjoint (Ioc 0 ε) (Ioc ε R) := Ioc_disjoint_Ioc_of_le le_rfl
      have houter_int : IntegrableOn (fun t ↦ ∫ s in Ioc ε R, g s t) (Ioc 0 R) volume :=
        hg_int.integral_prod_right
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
        (houter_int.mono_set (Ioc_subset_Ioc_right hεR.le))
        (houter_int.mono_set (Ioc_subset_Ioc_left hε0.le))]
      congr 1
      · have hpart1 : ∀ t ∈ Ioc 0 ε,
            ∫ s in Ioc ε R, g s t = Real.log (R / ε) * (t * L t) := fun t ht ↦ by
          have heq : ∀ s ∈ Ioc ε R, g s t = s⁻¹ * (t * L t) := fun s hs ↦ by
            simp [g, ht.2.trans hs.1.le]
          rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_mul_const,
            ← intervalIntegral.integral_of_le hεR.le, integral_inv_of_pos hε0 hR]
        rw [setIntegral_congr_fun measurableSet_Ioc hpart1, integral_const_mul,
          intervalIntegral.integral_of_le hε0.le]
      · rw [intervalIntegral.integral_of_le hεR.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have ht0 : 0 < t := hε0.trans ht.1
        have heq_icc : ∀ s ∈ Ioc ε R, g s t =
            (Icc t R).indicator (fun s ↦ s⁻¹ * (t * L t)) s := fun s hs ↦ by
          by_cases hts : t ≤ s
          · have hmem : s ∈ Icc t R := ⟨hts, hs.2⟩
            rw [indicator_of_mem hmem]; simp [g, hts]
          · have hnot : s ∉ Icc t R := fun h ↦ hts h.1
            rw [indicator_of_notMem hnot]; simp [g, hts]
        have hsub_icc : Icc t R ⊆ Ioc ε R := fun s hs ↦ ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩
        rw [setIntegral_congr_fun measurableSet_Ioc heq_icc,
          setIntegral_indicator measurableSet_Icc, inter_eq_right.2 hsub_icc,
          integral_Icc_eq_integral_Ioc, integral_mul_const,
          ← intervalIntegral.integral_of_le ht.2, integral_inv_of_pos ht0 hR, mul_assoc]
    rw [hlhs, hswap, hrhs]
  have hM_tendsto : Tendsto (fun ε : ℝ ↦ discCircleMean h R - discCircleMean h ε)
      (𝓝[>] 0) (𝓝 (discCircleMean h R - h 0)) := by
    rw [← discCircleMean_zero h]
    exact tendsto_const_nhds.sub
      ((hM' 0 ⟨le_rfl, hR.le⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hRHS_tendsto : Tendsto
      (fun ε : ℝ ↦ (2 * Real.pi)⁻¹ * ((Real.log (R / ε) * ∫ t in (0 : ℝ)..ε, t * L t) +
        ∫ t in ε..R, Real.log (R / t) * t * L t))
      (𝓝[>] 0) (𝓝 ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..R, Real.log (R / t) * t * L t)) := by
    have hterm1 : Tendsto (fun ε : ℝ ↦ Real.log (R / ε) * ∫ t in (0 : ℝ)..ε, t * L t)
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ε : ℝ ↦ R * (2 * Real.pi * ML') * ε) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
        have h1 := htlog_le ε hε.1 hε.2.le
        have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..ε, t * L t :=
          intervalIntegral.integral_nonneg hε.1.le fun t ht ↦
            mul_nonneg ht.1 (hL_nn t ⟨ht.1, ht.2.trans hε.2.le⟩)
        have hint_le : ∫ t in (0 : ℝ)..ε, t * L t ≤ ε ^ 2 * (2 * Real.pi * ML') := by
          have hle1 : ∫ t in (0 : ℝ)..ε, t * L t ≤ ∫ _t in (0 : ℝ)..ε, ε * (2 * Real.pi * ML') :=
            intervalIntegral.integral_mono_on hε.1.le
              ((continuousOn_id.mul (hL_cont.mono (Icc_subset_Icc_right hε.2.le))
                ).intervalIntegrable_of_Icc hε.1.le)
              intervalIntegrable_const
              fun t ht ↦ mul_le_mul ht.2 (hL_le t ⟨ht.1, ht.2.trans hε.2.le⟩)
                (hL_nn t ⟨ht.1, ht.2.trans hε.2.le⟩) hε.1.le
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle1
          linarith [sq ε]
        have hlog_nn : 0 ≤ Real.log (R / ε) := Real.log_nonneg ((one_le_div hε.1).2 hε.2.le)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlog_nn hint_nn)]
        calc Real.log (R / ε) * ∫ t in (0 : ℝ)..ε, t * L t
            ≤ Real.log (R / ε) * (ε ^ 2 * (2 * Real.pi * ML')) :=
              mul_le_mul_of_nonneg_left hint_le hlog_nn
          _ = (ε * Real.log (R / ε)) * ((2 * Real.pi * ML') * ε) := by ring
          _ ≤ R * ((2 * Real.pi * ML') * ε) :=
              mul_le_mul_of_nonneg_right h1.2 (by positivity [hε.1.le])
          _ = R * (2 * Real.pi * ML') * ε := by ring
      · have h0 : Tendsto (fun ε : ℝ ↦ R * (2 * Real.pi * ML') * ε) (𝓝 0)
            (𝓝 (R * (2 * Real.pi * ML') * 0)) := tendsto_const_nhds.mul tendsto_id
        rw [mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
    have hterm2 : Tendsto (fun ε : ℝ ↦ ∫ t in ε..R, Real.log (R / t) * t * L t)
        (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..R, Real.log (R / t) * t * L t)) := by
      have hF_icc : IntegrableOn (fun t : ℝ ↦ Real.log (R / t) * t * L t) [[0, R]] volume := by
        rw [uIcc_of_le hR.le, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1 hF_int
      have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ t in ε..R, Real.log (R / t) * t * L t)
          (Icc 0 R) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval_left hF_icc
        simpa only [uIcc_of_le hR.le] using hprim
      have h0 : ContinuousWithinAt (fun ε ↦ ∫ t in ε..R, Real.log (R / t) * t * L t)
          (Icc 0 R) 0 := hcont 0 ⟨le_rfl, hR.le⟩
      exact h0.tendsto.mono_left (nhdsWithin_le_iff.2 (mem_nhdsWithin.2
        ⟨Iio R, isOpen_Iio, hR, fun x hx ↦ ⟨hx.2.le, hx.1.le⟩⟩))
    have hsum_t := (hterm1.add hterm2).const_mul (2 * Real.pi)⁻¹
    rw [zero_add] at hsum_t
    exact hsum_t
  have h1d : discCircleMean h R - h 0 =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..R, Real.log (R / t) * t * L t :=
    tendsto_nhds_unique hM_tendsto
      (hRHS_tendsto.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
        exact (heps_eq ε hε.1 hε.2).symm))
  rw [h1d]
  congr 1
  have hpol_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 * (Real.log (R / ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖) *
        lap2D h ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))))
      (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ ↦ p.1 * (Real.log (R / ‖(p.1 : ℂ) * unitCircle p.2‖) *
          lap2D h ((p.1 : ℂ) * unitCircle p.2)))
        (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) := by
      have hnorm_pos : ∀ p ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi,
          ‖(p.1 : ℂ) * unitCircle p.2‖ ≠ 0 := fun p hp ↦ by
        rw [norm_ofReal_mul_unitCircle hp.1.1.le]; exact hp.1.1.ne'
      have hdiv_pos : ∀ p ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi,
          R / ‖(p.1 : ℂ) * unitCircle p.2‖ ≠ 0 := fun p hp ↦
        div_ne_zero hR.ne' (hnorm_pos p hp)
      have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * unitCircle p.2)
          (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) :=
        ((Complex.ofRealCLM.continuous.comp continuous_fst).mul
          (continuous_unitCircle.comp continuous_snd)).continuousOn
      exact continuousOn_fst.mul
        ((Real.continuousOn_log.comp (continuousOn_const.div hmap.norm hnorm_pos) hdiv_pos).mul
          (hlap_cont.comp hmap fun p hp ↦
            mem_closedBall_zero_iff.2
              (by rw [norm_ofReal_mul_unitCircle hp.1.1.le]; exact hp.1.2.le)))
    have hbox_lt : volume (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    refine IntegrableOn.of_bound hbox_lt
      (hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)) (R * ML') ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have hnm : ‖(p.1 : ℂ) * unitCircle p.2‖ = p.1 := norm_ofReal_mul_unitCircle hp.1.1.le p.2
    have hmem : (p.1 : ℂ) * unitCircle p.2 ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, hnm]; exact hp.1.2.le
    have h1 := htlog_le p.1 hp.1.1 hp.1.2.le
    change ‖p.1 * (Real.log (R / ‖(p.1 : ℂ) * unitCircle p.2‖) *
      lap2D h ((p.1 : ℂ) * unitCircle p.2))‖ ≤ R * ML'
    rw [hnm, Real.norm_eq_abs, ← mul_assoc,
      abs_of_nonneg (mul_nonneg h1.1 (hΔ _ hmem))]
    exact mul_le_mul h1.2 (hlap_le _ hmem) (hΔ _ hmem) hR.le
  rw [integral_ball_eq_polar hR hpol_int]
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have hnorm_t (θ : ℝ) : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = t :=
    norm_ofReal_mul_unitCircle ht.1.le θ
  simp_rw [hnorm_t, intervalIntegral.integral_const_mul]
  dsimp only [L, unitCircle]; ring

end CircleMeanAndJensen

end BandoMabuchi
end TauCeti

end
