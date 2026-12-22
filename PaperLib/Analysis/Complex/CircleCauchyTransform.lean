module

public import PaperLib.Analysis.Complex.ExteriorHerglotz.Regularity
public import Mathlib.Analysis.Polynomial.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.Removability.Circle

/-!
# Unit-Circle Cauchy Transform, Plemelj--Sokhotskii Jump, and Jump Reconstruction

Unit-circle Cauchy integral operator `Complex.circleCauchyTransform` and its continuous boundary
extensions `Complex.circleCauchyExtPlus` (on `Metric.closedBall 0 1`) and
`Complex.circleCauchyExtMinus` (on `(Metric.ball 0 1)ᶜ`) derived from
`PaperLib.Analysis.Complex.ExteriorHerglotz`.

## Main declarations

* `Complex.circleCauchyTransform`, `Complex.circleCauchyBdryPlus`,
  `Complex.circleCauchyBdryMinus`, `Complex.circleCauchyExtPlus`,
  `Complex.circleCauchyExtMinus`: Cauchy integral on `Metric.sphere 0 1`, interior/exterior
  boundary values, and continuous extensions.
* `Complex.circleCauchyTransform_eq_circleIntegral`,
  `Complex.circleCauchyTransform_eq_interiorHerglotz`,
  `Complex.circleCauchyTransform_eq_exteriorHerglotz`,
  `Complex.circleCauchyExtPlus_eq_interiorHerglotzExt`,
  `Complex.circleCauchyExtMinus_eq_exteriorHerglotzExt`: equivalence with the contour integral and
  decomposition via the interior/exterior Herglotz transforms.
* `Complex.differentiableOn_circleCauchyTransform_ball`,
  `Complex.differentiableOn_circleCauchyTransform_compl_closedBall`,
  `Complex.differentiableOn_circleCauchyTransform_compl_sphere`,
  `Complex.analyticOnNhd_circleCauchyTransform_compl_sphere`: holomorphy off `Metric.sphere 0 1`.
* `Complex.continuousOn_circleCauchyExtPlus`, `Complex.continuousOn_circleCauchyExtMinus`,
  `Complex.circleCauchyBdryPlus_sub_circleCauchyBdryMinus`: Privalov continuous extensions and the
  pointwise Plemelj--Sokhotskii jump formula `C₊[f; η] - C₋[f; η] = f η`.
* `Complex.circleCauchyTransform_add`, `Complex.circleCauchyTransform_smul`,
  `Complex.circleCauchyTransform_zero_pt`, `Complex.hasSum_circleCauchyTransform_ball`,
  `Complex.hasSum_circleCauchyTransform_compl_closedBall`,
  `Complex.tendsto_circleCauchyTransform_cobounded`,
  `Complex.circleCauchyTransform_eq_mul_pow_of_coeff_eq_zero`,
  `Complex.isBigO_circleCauchyTransform_ball_of_coeff_eq_zero`,
  `Complex.circleCauchyTransform_eq_zpow_mul_of_coeff_eq_zero`,
  `Complex.isBigO_circleCauchyTransform_cobounded_of_coeff_eq_zero`,
  `Complex.circleCauchyTransform_laurentPoly`: linearity, series expansions, and asymptotics.
* `Complex.holderOn_sphere_const`, `Complex.holderOn_sphere_add`, `Complex.holderOn_sphere_neg`,
  `Complex.holderOn_sphere_sub`, `Complex.holderOn_sphere_comp_neg`,
  `Complex.holderOn_sphere_smul`, `Complex.holderOn_sphere_mul`, `Complex.holderOn_sphere_id`,
  `Complex.holderOn_sphere_polynomial`, `Complex.holderOn_sphere_zpow`: Hölder algebra on
  `Metric.sphere 0 1`.
* `Complex.differentiable_piecewise_sphere`,
  `Complex.eqOn_circleCauchyTransform_of_jump`,
  `Complex.eq_zero_of_circle_no_jump`: circle Painlevé gluing and scalar Riemann--Hilbert
  jump reconstruction.

## References

* Roozbeh Gharakhloo, Nicholas S. Witte, *The $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the
  Unit Circle: Further Properties and Riemann-Hilbert Characterizations*, arXiv:2607.00231
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Bornology Filter MeasureTheory Metric Real Set Topology
open scoped Real

namespace Complex

/-! ### Core Definitions -/

section Defs

/-- The unit-circle Cauchy transform
`C[f; z] = (2πi)⁻¹ ∮_{|ζ|=1} f(ζ)/(ζ-z) dζ = (2π)⁻¹ ∫_0^{2π} f(e^{iθ}) e^{iθ}/(e^{iθ}-z) dθ`. -/
noncomputable def circleCauchyTransform (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z))

/-- Definitional formula for `Complex.circleCauchyTransform`. -/
theorem circleCauchyTransform_def (f : ℂ → ℂ) (z : ℂ) :
    circleCauchyTransform f z = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z)) := by
  unfold circleCauchyTransform; rfl

/-- The interior boundary value `C₊[f; η]` of `Complex.circleCauchyTransform` at
`η ∈ Metric.sphere 0 1`. -/
noncomputable def circleCauchyBdryPlus (f : ℂ → ℂ) (η : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 + interiorHerglotzBdry f η)

/-- Definitional formula for `Complex.circleCauchyBdryPlus`. -/
theorem circleCauchyBdryPlus_def (f : ℂ → ℂ) (η : ℂ) :
    circleCauchyBdryPlus f η =
      (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 + interiorHerglotzBdry f η) := by
  unfold circleCauchyBdryPlus; rfl

/-- The exterior boundary value `C₋[f; η]` of `Complex.circleCauchyTransform` at
`η ∈ Metric.sphere 0 1`. -/
noncomputable def circleCauchyBdryMinus (f : ℂ → ℂ) (η : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 - exteriorHerglotzBdry f η)

/-- Definitional formula for `Complex.circleCauchyBdryMinus`. -/
theorem circleCauchyBdryMinus_def (f : ℂ → ℂ) (η : ℂ) :
    circleCauchyBdryMinus f η =
      (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 - exteriorHerglotzBdry f η) := by
  unfold circleCauchyBdryMinus; rfl

/-- Continuous extension of `Complex.circleCauchyTransform f` to `Metric.closedBall 0 1`, agreeing
with `circleCauchyTransform f` on `Metric.ball 0 1` and `circleCauchyBdryPlus f` on
`Metric.sphere 0 1`. -/
noncomputable def circleCauchyExtPlus (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then circleCauchyTransform f z else circleCauchyBdryPlus f z

/-- Definitional formula for `Complex.circleCauchyExtPlus`. -/
theorem circleCauchyExtPlus_def (f : ℂ → ℂ) (z : ℂ) :
    circleCauchyExtPlus f z =
      if ‖z‖ < 1 then circleCauchyTransform f z else circleCauchyBdryPlus f z := by
  unfold circleCauchyExtPlus; rfl

@[simp, grind =] theorem circleCauchyExtPlus_of_norm_lt_one (f : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    circleCauchyExtPlus f z = circleCauchyTransform f z := by
  unfold circleCauchyExtPlus; exact ite_eq_left hz

@[simp, grind =] theorem circleCauchyExtPlus_of_one_le_norm (f : ℂ → ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    circleCauchyExtPlus f z = circleCauchyBdryPlus f z := by
  unfold circleCauchyExtPlus; exact ite_eq_right (not_lt.mpr hz)

/-- Continuous extension of `Complex.circleCauchyTransform f` to `(Metric.ball 0 1)ᶜ`, agreeing
with `circleCauchyTransform f` on `(Metric.closedBall 0 1)ᶜ` and `circleCauchyBdryMinus f` on
`Metric.sphere 0 1`. -/
noncomputable def circleCauchyExtMinus (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 1 < ‖z‖ then circleCauchyTransform f z else circleCauchyBdryMinus f z

/-- Definitional formula for `Complex.circleCauchyExtMinus`. -/
theorem circleCauchyExtMinus_def (f : ℂ → ℂ) (z : ℂ) :
    circleCauchyExtMinus f z =
      if 1 < ‖z‖ then circleCauchyTransform f z else circleCauchyBdryMinus f z := by
  unfold circleCauchyExtMinus; rfl

@[simp, grind =] theorem circleCauchyExtMinus_of_one_lt_norm (f : ℂ → ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    circleCauchyExtMinus f z = circleCauchyTransform f z := by
  unfold circleCauchyExtMinus; exact ite_eq_left hz

@[simp, grind =] theorem circleCauchyExtMinus_of_norm_le_one (f : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    circleCauchyExtMinus f z = circleCauchyBdryMinus f z := by
  unfold circleCauchyExtMinus; exact ite_eq_right (not_lt.mpr hz)

end Defs

/-! ### Elementary Helpers, Herglotz Bridges, and Analyticity -/

section Helpers

private lemma circleMap_zero_one_eq_exp' (θ : ℝ) :
    circleMap (0 : ℂ) 1 θ = Complex.exp (Complex.I * θ) := by simp [circleMap, mul_comm]

private lemma norm_exp_I_mul'' (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_mul_mem_sphere'' (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_exp_I_mul'']

private lemma exp_I_mul_ne_zero' (θ : ℝ) : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

private lemma continuous_exp_I_mul'' :
    Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma exp_I_mul_sub_ne_zero' {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - z ≠ 0 := fun h ↦
  hz ((sub_eq_zero.mp h).symm ▸ exp_I_mul_mem_sphere'' θ)

private lemma holder_const_nonneg' {f : ℂ → ℂ} {α H : ℝ}
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    0 ≤ H := by
  have h := hfH 1 (by simp) (-1) (by simp)
  have hn : (0 : ℝ) < ‖(1 : ℂ) - (-1)‖ ^ α := by
    rw [show (1 : ℂ) - (-1) = 2 by ring, Complex.norm_ofNat]; positivity
  nlinarith [norm_nonneg (f 1 - f (-1))]

private lemma continuousOn_of_holder_sphere' {f : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ContinuousOn f (sphere 0 1) := by
  have hH0 := holder_const_nonneg' hfH
  rw [Metric.continuousOn_iff]
  intro η hη ε hε
  refine ⟨(ε / (H + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun ζ hζ hd ↦ ?_⟩
  rw [dist_eq_norm] at hd ⊢
  calc ‖f ζ - f η‖ ≤ (H + 1) * ‖ζ - η‖ ^ α := (hfH ζ hζ η hη).trans (by gcongr; linarith)
    _ < (H + 1) * ((ε / (H + 1)) ^ (1 / α)) ^ α :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hd hα) (by linarith)
    _ = ε := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
        field_simp [(by linarith : (0 : ℝ) < H + 1).ne']

private lemma circleIntegrable_of_holder' {f : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    CircleIntegrable f 0 1 :=
  (continuousOn_of_holder_sphere' hα hfH).circleIntegrable (by norm_num)

private lemma intervalIntegrable_exp_mul_sub_inv {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1)
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z)))
      volume 0 (2 * Real.pi) := by
  have hf' : IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))
      volume 0 (2 * Real.pi) :=
    (circleIntegrable_def f 0 1).mp hf |>.congr fun θ _ ↦ by rw [circleMap_zero_one_eq_exp']
  have hc : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * θ) /
      (Complex.exp (Complex.I * θ) - z)) :=
    continuous_exp_I_mul''.div (continuous_exp_I_mul''.sub continuous_const)
      (exp_I_mul_sub_ne_zero' hz)
  exact hf'.mul_continuousOn hc.continuousOn

private lemma intervalIntegrable_herglotz_int_mul {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1)
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) *
      ((Complex.exp (Complex.I * θ) + z) / (Complex.exp (Complex.I * θ) - z)))
      volume 0 (2 * Real.pi) := by
  have hf' : IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))
      volume 0 (2 * Real.pi) :=
    (circleIntegrable_def f 0 1).mp hf |>.congr fun θ _ ↦ by rw [circleMap_zero_one_eq_exp']
  have hc : Continuous (fun θ : ℝ ↦ (Complex.exp (Complex.I * θ) + z) /
      (Complex.exp (Complex.I * θ) - z)) :=
    (continuous_exp_I_mul''.add continuous_const).div
      (continuous_exp_I_mul''.sub continuous_const) (exp_I_mul_sub_ne_zero' hz)
  exact hf'.mul_continuousOn hc.continuousOn

private lemma intervalIntegrable_herglotz_ext_mul {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1)
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) *
      ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))))
      volume 0 (2 * Real.pi) := by
  have h1 := (intervalIntegrable_herglotz_int_mul hf hz).neg
  refine h1.congr fun θ _ ↦ ?_
  simp only [Pi.neg_apply]
  have hne : Complex.exp (Complex.I * θ) - z ≠ 0 := exp_I_mul_sub_ne_zero' hz θ
  have hne' : z - Complex.exp (Complex.I * θ) ≠ 0 := fun h ↦ hne (by linear_combination -h)
  field_simp [hne, hne']; ring

private lemma intervalIntegrable_circleFourierZero {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) :
    IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ)) ^ (-(0 : ℤ))) volume 0 (2 * Real.pi) := by
  simpa only [neg_zero, zpow_zero, mul_one] using
    ((circleIntegrable_def f 0 1).mp hf).congr fun θ _ ↦ by rw [circleMap_zero_one_eq_exp']

private lemma intervalIntegrable_rpow_shifted {α : ℝ} (hα : 0 < α) (φ : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ |θ - φ| ^ (α - 1)) volume (φ - Real.pi) (φ + Real.pi) := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (α - 1)) volume 0 Real.pi :=
    (intervalIntegral.intervalIntegrable_rpow' (r := α - 1) (by linarith)).congr fun t ht ↦ by
      rw [uIoc_of_le Real.pi_pos.le] at ht; rw [abs_of_pos ht.1]
  have h2 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (α - 1)) volume (-Real.pi) 0 := by
    simpa [abs_neg] using (IntervalIntegrable.iff_comp_neg (f := fun t : ℝ ↦ |t| ^ (α - 1))
      (a := -Real.pi) (b := 0)).mpr (by simpa using h1.symm)
  have hfull : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (α - 1)) volume (-Real.pi) Real.pi :=
    h2.trans h1
  have hsh := hfull.comp_sub_right φ
  rwa [show -Real.pi + φ = φ - Real.pi by ring, show Real.pi + φ = φ + Real.pi by ring] at hsh

private lemma intervalIntegrable_bdry_integrand_int {f : ℂ → ℂ} {α H : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α)
    {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) :
    IntervalIntegrable (fun θ : ℝ ↦ (f (Complex.exp (Complex.I * θ)) - f η) *
      ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η)))
      volume 0 (2 * Real.pi) := by
  have hfC := continuousOn_of_holder_sphere' hα hfH
  have hH0 := holder_const_nonneg' hfH
  obtain ⟨φ, hφ⟩ := exp_arg_eq_of_mem_sphere hη
  have hper : Function.Periodic (fun θ : ℝ ↦ (f (Complex.exp (Complex.I * θ)) - f η) *
      ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η))) (2 * Real.pi) :=
    periodic_exp_I_mul_comp fun ζ ↦ (f ζ - f η) * ((ζ + η) / (ζ - η))
  have haes : AEStronglyMeasurable (fun θ : ℝ ↦ (f (Complex.exp (Complex.I * θ)) - f η) *
      ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η)))
      (volume.restrict (uIoc (φ - Real.pi) (φ + Real.pi))) := by
    have hc : ContinuousOn (fun θ : ℝ ↦ (f (Complex.exp (Complex.I * θ)) - f η) *
        ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η)))
        ({θ : ℝ | θ ≠ φ} ∩ uIcc (φ - Real.pi) (φ + Real.pi)) := by
      refine ((hfC.comp continuous_exp_I_mul''.continuousOn fun θ _ ↦
        exp_I_mul_mem_sphere'' θ).sub continuousOn_const).mul ?_
      refine ((continuous_exp_I_mul''.continuousOn.add continuousOn_const).div
        (continuous_exp_I_mul''.continuousOn.sub continuousOn_const) ?_)
      intro θ hθ hsub
      have ht := hθ.2
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
      have h1 : Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) = 1 := by
        rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, sub_eq_zero.mp hsub, hφ, div_self
          (by rw [← hφ]; exact exp_I_mul_ne_zero' φ)]
      have hbd : (2 / Real.pi) * |θ - φ| ≤ ‖Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - 1‖ :=
        two_div_pi_mul_abs_le_norm_exp_sub_one (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [h1, sub_self, norm_zero] at hbd
      have hpos : 0 < (2 / Real.pi) * |θ - φ| :=
        mul_pos (div_pos (by norm_num) Real.pi_pos) (abs_pos.mpr (sub_ne_zero.mpr hθ.1))
      linarith
    have hm : AEStronglyMeasurable (fun θ : ℝ ↦ (f (Complex.exp (Complex.I * θ)) - f η) *
        ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η)))
        (volume.restrict ({θ : ℝ | θ ≠ φ} ∩ uIcc (φ - Real.pi) (φ + Real.pi))) :=
      hc.aestronglyMeasurable
        (MeasurableSet.inter (measurableSet_singleton φ).compl measurableSet_uIcc)
    have hae : volume.restrict (uIoc (φ - Real.pi) (φ + Real.pi)) =
        volume.restrict ({θ : ℝ | θ ≠ φ} ∩ uIcc (φ - Real.pi) (φ + Real.pi)) := by
      rw [Measure.restrict_congr_set]
      have hd1 : uIoc (φ - Real.pi) (φ + Real.pi) \
          ({θ : ℝ | θ ≠ φ} ∩ uIcc (φ - Real.pi) (φ + Real.pi)) ⊆ {φ} := fun x hx ↦ by
        rcases hx with ⟨h2, h1⟩
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at h2
        by_contra hne
        exact h1 ⟨hne, by rw [uIcc_of_le (by linarith [Real.pi_pos])]; exact Ioc_subset_Icc_self h2⟩
      have hd2 : ({θ : ℝ | θ ≠ φ} ∩ uIcc (φ - Real.pi) (φ + Real.pi)) \
          uIoc (φ - Real.pi) (φ + Real.pi) ⊆ {φ - Real.pi} := fun x hx ↦ by
        rcases hx with ⟨⟨_, h2⟩, h1⟩
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at h2
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at h1
        have hle : x ≤ φ - Real.pi := by
          by_contra hgt; push Not at hgt; exact h1 ⟨hgt, h2.2⟩
        exact le_antisymm hle h2.1
      rw [ae_eq_set]
      exact ⟨measure_mono_null hd1 (measure_singleton _),
        measure_mono_null hd2 (measure_singleton _)⟩
    rwa [← hae] at hm
  have hint_shift : IntervalIntegrable (fun θ : ℝ ↦ (f (Complex.exp (Complex.I * θ)) - f η) *
      ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η)))
      volume (φ - Real.pi) (φ + Real.pi) := by
    refine ((intervalIntegrable_rpow_shifted hα φ).const_mul
      (2 * H * (2 / Real.pi) ^ (α - 1))).mono_fun haes ?_
    change ∀ᵐ θ ∂volume.restrict (uIoc (φ - Real.pi) (φ + Real.pi)), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton φ)] with θ hθφ hmem
    have hθ_ne : θ ≠ φ := hθφ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hmem
    set ζ : ℂ := Complex.exp (Complex.I * θ)
    have hζs : ζ ∈ sphere (0 : ℂ) 1 := exp_I_mul_mem_sphere'' θ
    have hdist_lo : (2 / Real.pi) * |θ - φ| ≤ ‖ζ - η‖ := by
      have h1 : ζ - η = Complex.exp (Complex.I * φ) *
          (Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - 1) := by
        rw [← hφ, mul_sub, mul_one, ← Complex.exp_add]
        dsimp only [ζ]; rw [Complex.ofReal_sub]; congr 3; ring
      rw [h1, norm_mul, norm_exp_I_mul'', one_mul]
      exact two_div_pi_mul_abs_le_norm_exp_sub_one
        (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
    have hpos_t : 0 < |θ - φ| := abs_pos.mpr (sub_ne_zero.mpr hθ_ne)
    have hdist_pos : 0 < ‖ζ - η‖ := by linarith [show 0 < (2 / Real.pi) * |θ - φ| by positivity]
    have hnum_le : ‖ζ + η‖ ≤ 2 := by
      have := norm_add_le ζ η
      rw [mem_sphere_zero_iff_norm.mp hζs, mem_sphere_zero_iff_norm.mp hη] at this; linarith
    have hpow : ‖ζ - η‖ ^ (α - 1) ≤ (2 / Real.pi) ^ (α - 1) * |θ - φ| ^ (α - 1) := by
      rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hdist_lo (by linarith)
    calc ‖(f ζ - f η) * ((ζ + η) / (ζ - η))‖
        = ‖f ζ - f η‖ * (‖ζ + η‖ / ‖ζ - η‖) := by rw [norm_mul, norm_div]
      _ ≤ (H * ‖ζ - η‖ ^ α) * (2 / ‖ζ - η‖) := by
          refine mul_le_mul (hfH ζ hζs η hη) (div_le_div_of_nonneg_right hnum_le (norm_nonneg _))
            (by positivity) (by positivity)
      _ = 2 * H * (‖ζ - η‖ ^ α / ‖ζ - η‖) := by ring
      _ = 2 * H * ‖ζ - η‖ ^ (α - 1) := by rw [Real.rpow_sub hdist_pos, Real.rpow_one]
      _ ≤ 2 * H * ((2 / Real.pi) ^ (α - 1) * |θ - φ| ^ (α - 1)) := by gcongr
      _ = ‖2 * H * (2 / Real.pi) ^ (α - 1) * |θ - φ| ^ (α - 1)‖ := by
          rw [Real.norm_of_nonneg (by positivity)]; ring
  have h1 := (hper.intervalIntegrable_iff (t₁ := 0) (t₂ := φ - Real.pi)).mpr
    (by simpa [show φ - Real.pi + 2 * Real.pi = φ + Real.pi by ring] using hint_shift)
  simpa using h1

private lemma intervalIntegrable_bdry_integrand_ext {f : ℂ → ℂ} {α H : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α)
    {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) :
    IntervalIntegrable (fun θ : ℝ ↦ (f (Complex.exp (Complex.I * θ)) - f η) *
      ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ))))
      volume 0 (2 * Real.pi) := by
  refine (intervalIntegrable_bdry_integrand_int hα hα1 hfH hη).neg.congr fun θ _ ↦ ?_
  simp only [Pi.neg_apply]
  by_cases hEq : Complex.exp (Complex.I * θ) = η
  · simp [hEq]
  · have h1 : Complex.exp (Complex.I * θ) - η ≠ 0 := sub_ne_zero.mpr hEq
    have h2 : η - Complex.exp (Complex.I * θ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
    field_simp [h1, h2]; ring

end Helpers

/-! ### Herglotz Decomposition, Holomorphy, and Plemelj--Sokhotskii Jump -/

section Plemelj

/-- `circleCauchyTransform f z` coincides with the unit-circle contour integral
`(2πi)⁻¹ ∮ ζ in C(0, 1), f ζ / (ζ - z)`. -/
theorem circleCauchyTransform_eq_circleIntegral (f : ℂ → ℂ) (z : ℂ) :
    circleCauchyTransform f z =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, 1), f ζ / (ζ - z) := by
  rw [circleCauchyTransform_def, circleIntegral]
  have hinv : (2 * Real.pi * Complex.I : ℂ)⁻¹ = (2 * Real.pi : ℂ)⁻¹ * Complex.I⁻¹ := by
    rw [mul_inv_rev, mul_comm]
  rw [hinv, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [deriv_circleMap, circleMap_zero_one_eq_exp', smul_eq_mul]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]

/-- On `(sphere 0 1)ᶜ`,
`circleCauchyTransform f z = (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 + interiorHerglotz f z)`. -/
theorem circleCauchyTransform_eq_interiorHerglotz {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1)
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    circleCauchyTransform f z =
      (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 + interiorHerglotz f z) := by
  rw [circleCauchyTransform_def, circleFourierCoeff_def, interiorHerglotz_def, ← mul_add,
    ← intervalIntegral.integral_add (intervalIntegrable_circleFourierZero hf)
      (intervalIntegrable_herglotz_int_mul hf hz),
    ← mul_assoc, mul_comm (2 : ℂ)⁻¹ (2 * Real.pi : ℂ)⁻¹, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul (2 : ℂ)⁻¹]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hne := exp_I_mul_sub_ne_zero' hz θ
  simp only [neg_zero, zpow_zero, mul_one]
  field_simp [hne]; ring

/-- On `(sphere 0 1)ᶜ`,
`circleCauchyTransform f z = (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 - exteriorHerglotz f z)`. -/
theorem circleCauchyTransform_eq_exteriorHerglotz {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1)
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    circleCauchyTransform f z =
      (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 - exteriorHerglotz f z) := by
  rw [circleCauchyTransform_def, circleFourierCoeff_def, exteriorHerglotz_def, ← mul_sub,
    ← intervalIntegral.integral_sub (intervalIntegrable_circleFourierZero hf)
      (intervalIntegrable_herglotz_ext_mul hf hz),
    ← mul_assoc, mul_comm (2 : ℂ)⁻¹ (2 * Real.pi : ℂ)⁻¹, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul (2 : ℂ)⁻¹]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hne : z - Complex.exp (Complex.I * θ) ≠ 0 := fun h ↦
    exp_I_mul_sub_ne_zero' hz θ (by linear_combination -h)
  have hne' := exp_I_mul_sub_ne_zero' hz θ
  simp only [neg_zero, zpow_zero, mul_one]
  field_simp [hne, hne']; ring

/-- For all `z : ℂ`, `circleCauchyExtPlus f z` decomposes via `interiorHerglotzExt f z`. -/
theorem circleCauchyExtPlus_eq_interiorHerglotzExt {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1)
    {z : ℂ} :
    circleCauchyExtPlus f z =
      (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 + interiorHerglotzExt f z) := by
  by_cases hz : ‖z‖ < 1
  · have hns : z ∉ sphere (0 : ℂ) 1 := by simp [hz.ne]
    rw [circleCauchyExtPlus_of_norm_lt_one f hz, interiorHerglotzExt_of_norm_lt_one f hz,
      circleCauchyTransform_eq_interiorHerglotz hf hns]
  · push Not at hz
    rw [circleCauchyExtPlus_of_one_le_norm f hz, interiorHerglotzExt_of_one_le_norm f hz,
      circleCauchyBdryPlus_def]

/-- For all `z : ℂ`, `circleCauchyExtMinus f z` decomposes via `exteriorHerglotzExt f z`. -/
theorem circleCauchyExtMinus_eq_exteriorHerglotzExt {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1)
    {z : ℂ} :
    circleCauchyExtMinus f z =
      (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 - exteriorHerglotzExt f z) := by
  by_cases hz : 1 < ‖z‖
  · have hns : z ∉ sphere (0 : ℂ) 1 := by simp [hz.ne']
    rw [circleCauchyExtMinus_of_one_lt_norm f hz, exteriorHerglotzExt_of_one_lt_norm f hz,
      circleCauchyTransform_eq_exteriorHerglotz hf hns]
  · push Not at hz
    rw [circleCauchyExtMinus_of_norm_le_one f hz, exteriorHerglotzExt_of_norm_le_one f hz,
      circleCauchyBdryMinus_def]

/-- `circleCauchyTransform f` is complex differentiable on `Metric.ball 0 1`. -/
theorem differentiableOn_circleCauchyTransform_ball {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) :
    DifferentiableOn ℂ (circleCauchyTransform f) (ball (0 : ℂ) 1) := by
  have h := ((differentiableOn_const (circleFourierCoeff f 0)).add
    (differentiableOn_interiorHerglotz hf)).const_mul (2 : ℂ)⁻¹
  refine h.congr fun z hz ↦ ?_
  have hns : z ∉ sphere (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz; simp [hz.ne]
  exact circleCauchyTransform_eq_interiorHerglotz hf hns

/-- `circleCauchyTransform f` is complex differentiable on `(Metric.closedBall 0 1)ᶜ`. -/
theorem differentiableOn_circleCauchyTransform_compl_closedBall {f : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) :
    DifferentiableOn ℂ (circleCauchyTransform f) (closedBall (0 : ℂ) 1)ᶜ := by
  have h := ((differentiableOn_const (circleFourierCoeff f 0)).sub
    (differentiableOn_exteriorHerglotz hf)).const_mul (2 : ℂ)⁻¹
  refine h.congr fun z hz ↦ ?_
  have hns : z ∉ sphere (0 : ℂ) 1 := by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz; simp [hz.ne']
  exact circleCauchyTransform_eq_exteriorHerglotz hf hns

/-- `circleCauchyTransform f` is complex differentiable on `(Metric.sphere 0 1)ᶜ`. -/
theorem differentiableOn_circleCauchyTransform_compl_sphere {f : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) :
    DifferentiableOn ℂ (circleCauchyTransform f) (sphere (0 : ℂ) 1)ᶜ := by
  intro z hz
  rw [mem_compl_iff, mem_sphere_zero_iff_norm] at hz
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact ((differentiableOn_circleCauchyTransform_ball hf).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))).differentiableWithinAt
  · exact ((differentiableOn_circleCauchyTransform_compl_closedBall hf).differentiableAt
      (isClosed_closedBall.isOpen_compl.mem_nhds (by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hgt))).differentiableWithinAt

/-- `circleCauchyTransform f` is analytic on `(Metric.sphere 0 1)ᶜ`. -/
theorem analyticOnNhd_circleCauchyTransform_compl_sphere {f : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) :
    AnalyticOnNhd ℂ (circleCauchyTransform f) (sphere (0 : ℂ) 1)ᶜ :=
  (differentiableOn_circleCauchyTransform_compl_sphere hf).analyticOnNhd
    isClosed_sphere.isOpen_compl

/-- **Continuous interior extension**: for `α ∈ (0, 1)` and `α`-Hölder `f` on `Metric.sphere 0 1`,
`circleCauchyExtPlus f` is continuous on `Metric.closedBall 0 1`. -/
theorem continuousOn_circleCauchyExtPlus {f : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ContinuousOn (circleCauchyExtPlus f) (closedBall (0 : ℂ) 1) := by
  have hci := circleIntegrable_of_holder' hα hfH
  refine ((continuousOn_const (c := (2 : ℂ)⁻¹)).mul
    ((continuousOn_const (c := circleFourierCoeff f 0)).add
      (continuousOn_interiorHerglotzExt hα hα1 hfH))).congr fun z _ ↦ ?_
  exact circleCauchyExtPlus_eq_interiorHerglotzExt hci

/-- **Continuous exterior extension**: for `α ∈ (0, 1)` and `α`-Hölder `f` on `Metric.sphere 0 1`,
`circleCauchyExtMinus f` is continuous on `(Metric.ball 0 1)ᶜ`. -/
theorem continuousOn_circleCauchyExtMinus {f : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ContinuousOn (circleCauchyExtMinus f) (ball (0 : ℂ) 1)ᶜ := by
  have hci := circleIntegrable_of_holder' hα hfH
  refine ((continuousOn_const (c := (2 : ℂ)⁻¹)).mul
    ((continuousOn_const (c := circleFourierCoeff f 0)).sub
      (continuousOn_exteriorHerglotzExt hα hα1 hfH))).congr fun z _ ↦ ?_
  exact circleCauchyExtMinus_eq_exteriorHerglotzExt hci

/-- **Plemelj--Sokhotskii jump formula on the unit circle**: for `α ∈ (0, 1)` and `α`-Hölder `f` on
`Metric.sphere 0 1`, `C₊[f; η] - C₋[f; η] = f η` for every `η ∈ Metric.sphere 0 1`. -/
theorem circleCauchyBdryPlus_sub_circleCauchyBdryMinus {f : ℂ → ℂ} {α H : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α)
    {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) :
    circleCauchyBdryPlus f η - circleCauchyBdryMinus f η = f η := by
  rw [circleCauchyBdryPlus_def, circleCauchyBdryMinus_def]
  have hsum : interiorHerglotzBdry f η + exteriorHerglotzBdry f η = 2 * f η := by
    rw [interiorHerglotzBdry_def, exteriorHerglotzBdry_def]
    have hadd_int :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (f (Complex.exp (Complex.I * θ)) - f η) *
            ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η))) +
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (f (Complex.exp (Complex.I * θ)) - f η) *
            ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ)))) = 0 := by
      rw [← intervalIntegral.integral_add
        (intervalIntegrable_bdry_integrand_int hα hα1 hfH hη)
        (intervalIntegrable_bdry_integrand_ext hα hα1 hfH hη)]
      have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((f (Complex.exp (Complex.I * θ)) - f η) *
            ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η)) +
          (f (Complex.exp (Complex.I * θ)) - f η) *
            ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ)))) =
          ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        by_cases hEq : Complex.exp (Complex.I * θ) = η
        · simp [hEq]
        · have h1 : Complex.exp (Complex.I * θ) - η ≠ 0 := sub_ne_zero.mpr hEq
          have h2 : η - Complex.exp (Complex.I * θ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
          field_simp [h1, h2]; ring
      rw [hzero, intervalIntegral.integral_zero]
    calc f η + (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (f (Complex.exp (Complex.I * θ)) - f η) *
              ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η))) +
          (f η + (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (f (Complex.exp (Complex.I * θ)) - f η) *
              ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ)))))
        = 2 * f η + (2 * Real.pi : ℂ)⁻¹ * (
            (∫ θ in (0 : ℝ)..(2 * Real.pi), (f (Complex.exp (Complex.I * θ)) - f η) *
              ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η))) +
            (∫ θ in (0 : ℝ)..(2 * Real.pi), (f (Complex.exp (Complex.I * θ)) - f η) *
              ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ))))) := by ring
      _ = 2 * f η := by rw [hadd_int, mul_zero, add_zero]
  calc (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 + interiorHerglotzBdry f η) -
        (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 - exteriorHerglotzBdry f η)
      = (2 : ℂ)⁻¹ * (interiorHerglotzBdry f η + exteriorHerglotzBdry f η) := by ring
    _ = (2 : ℂ)⁻¹ * (2 * f η) := by rw [hsum]
    _ = f η := by ring

end Plemelj

/-! ### Linearity, Power/Laurent Series, and Moment Asymptotics -/

section Series

/-- Additivity of `Complex.circleCauchyTransform` off the unit circle. -/
theorem circleCauchyTransform_add {f g : ℂ → ℂ} (hf : CircleIntegrable f 0 1)
    (hg : CircleIntegrable g 0 1) {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    circleCauchyTransform (fun ζ ↦ f ζ + g ζ) z =
      circleCauchyTransform f z + circleCauchyTransform g z := by
  simp only [circleCauchyTransform_def, add_mul]
  rw [intervalIntegral.integral_add (intervalIntegrable_exp_mul_sub_inv hf hz)
    (intervalIntegrable_exp_mul_sub_inv hg hz), mul_add]

/-- Scalar homogeneity of `Complex.circleCauchyTransform`. -/
theorem circleCauchyTransform_smul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    circleCauchyTransform (fun ζ ↦ c * f ζ) z = c * circleCauchyTransform f z := by
  simp only [circleCauchyTransform_def, mul_assoc, intervalIntegral.integral_const_mul]; ring

/-- Value of `Complex.circleCauchyTransform` at the origin equals `circleFourierCoeff f 0`. -/
theorem circleCauchyTransform_zero_pt (f : ℂ → ℂ) :
    circleCauchyTransform f 0 = circleFourierCoeff f 0 := by
  simp only [circleCauchyTransform_def, circleFourierCoeff_def, sub_zero, neg_zero, zpow_zero,
    mul_one]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [div_self (exp_I_mul_ne_zero' θ), mul_one]

/-- **Interior Taylor series**: for `f` continuous on `Metric.sphere 0 1` and `‖z‖ < 1`,
`C[f; z] = ∑_{k=0}^∞ c_k(f) z^k`. -/
theorem hasSum_circleCauchyTransform_ball {f : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ circleFourierCoeff f (k : ℤ) * z ^ k) (circleCauchyTransform f z) := by
  by_cases hz0 : z = 0
  · subst hz0; rw [circleCauchyTransform_zero_pt]
    exact (hasSum_ite_eq 0 (circleFourierCoeff f 0)).congr_fun fun k ↦ by
      cases k <;> simp
  · have hns : z ∉ sphere (0 : ℂ) 1 := by simp [hz.ne]
    have hci : CircleIntegrable f 0 1 := hf.circleIntegrable (by norm_num)
    rw [circleCauchyTransform_eq_interiorHerglotz hci hns,
      interiorHerglotz_eq_exteriorHerglotz_inv f hz0]
    have hinv_cont : ContinuousOn (fun ζ : ℂ ↦ f ζ⁻¹) (sphere 0 1) :=
      hf.comp (continuousOn_inv₀.mono fun ζ hζ ↦ by
        rw [mem_sphere_zero_iff_norm] at hζ; exact norm_pos_iff.mp (by rw [hζ]; exact zero_lt_one))
        fun ζ hζ ↦ by rw [mem_sphere_zero_iff_norm] at hζ ⊢; simp [hζ]
    have hzinv : 1 < ‖z⁻¹‖ := by
      rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hz
    have hhs := hasSum_exteriorHerglotz hinv_cont hzinv
    have hcoeff : ∀ m : ℤ, circleFourierCoeff (fun ζ ↦ f ζ⁻¹) (-m) = circleFourierCoeff f m :=
      fun m ↦ by
        simp only [circleFourierCoeff_def, neg_neg]
        congr 1
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-m))
          (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
        rw [sub_zero, sub_self] at hsub
        rw [← hsub]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [show Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) =
            (Complex.exp (Complex.I * θ))⁻¹ by
          rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub,
            show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
            Complex.exp_two_pi_mul_I, one_div], zpow_neg, inv_zpow, inv_inv]
    have hsum := ((hasSum_ite_eq 0 (circleFourierCoeff f 0)).add hhs).mul_left (2 : ℂ)⁻¹
    refine hsum.congr_fun fun k ↦ ?_
    cases k with
    | zero =>
      have h0 := hcoeff 0
      simp only [neg_zero] at h0
      simp [h0]; ring
    | succ m =>
      have hm := hcoeff ((m + 1 : ℕ) : ℤ)
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, zpow_neg, inv_zpow, inv_inv, hm]
      rw [Nat.cast_add, Nat.cast_one, add_comm (m : ℤ) 1, zpow_add₀ hz0, zpow_one, zpow_natCast]
      ring

/-- **Exterior Laurent series**: for `f` continuous on `Metric.sphere 0 1` and `1 < ‖z‖`,
`C[f; z] = - ∑_{k=0}^∞ c_{-(k+1)}(f) z^{-(k+1)}`. -/
theorem hasSum_circleCauchyTransform_compl_closedBall {f : ℂ → ℂ}
    (hf : ContinuousOn f (sphere 0 1)) {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun k : ℕ ↦ -circleFourierCoeff f (-((k + 1 : ℕ) : ℤ)) *
      z ^ (-((k + 1 : ℕ) : ℤ))) (circleCauchyTransform f z) := by
  have hns : z ∉ sphere (0 : ℂ) 1 := by simp [hz.ne']
  have hci : CircleIntegrable f 0 1 := hf.circleIntegrable (by norm_num)
  rw [circleCauchyTransform_eq_exteriorHerglotz hci hns]
  have hhs := (hasSum_ite_eq 0 (circleFourierCoeff f 0)).sub (hasSum_exteriorHerglotz hf hz)
  have hsum := hhs.mul_left (2 : ℂ)⁻¹
  have hshift := (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ (2 : ℂ)⁻¹ *
    ((if k = 0 then circleFourierCoeff f 0 else 0) -
      if k = 0 then circleFourierCoeff f 0
      else 2 * circleFourierCoeff f (-(k : ℤ)) * z ^ (-(k : ℤ))))).mpr hsum
  simp only [Finset.sum_range_one, ↓reduceIte, sub_self, mul_zero, sub_zero] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_sub, mul_neg]
  ring

/-- `Complex.circleCauchyTransform f` vanishes at infinity (`Bornology.cobounded ℂ`). -/
theorem tendsto_circleCauchyTransform_cobounded {f : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 1)) :
    Tendsto (circleCauchyTransform f) (cobounded ℂ) (nhds 0) := by
  have hci := hf.circleIntegrable (by norm_num)
  have hlim : Tendsto (fun z ↦ (2 : ℂ)⁻¹ * (circleFourierCoeff f 0 - exteriorHerglotz f z))
      (cobounded ℂ) (nhds ((2 : ℂ)⁻¹ * (circleFourierCoeff f 0 - circleFourierCoeff f 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_exteriorHerglotz_cobounded hf))
  rw [sub_self, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [isBounded_def.mp
    (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ℂ) 1))] with z hz
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  exact (circleCauchyTransform_eq_exteriorHerglotz hci (by simp [hz.ne'])).symm

/-- Exact remainder expansion at `0` for `circleCauchyTransform`: if `c_k(f) = 0` for `k < N`, then
`circleCauchyTransform f z = (2π)⁻¹ ∫_0^{2π} f(e^{iθ}) e^{i(1-N)θ} / (e^{iθ} - z) dθ * z ^ N`
for all `z ∉ sphere 0 1`. -/
theorem circleCauchyTransform_eq_mul_pow_of_coeff_eq_zero {f : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) {N : ℕ} (hcoeff : ∀ k : ℕ, k < N → circleFourierCoeff f k = 0)
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    circleCauchyTransform f z =
      z ^ N * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Complex.exp (Complex.I * θ)) *
          ((Complex.exp (Complex.I * θ)) ^ (1 - (N : ℤ)) /
            (Complex.exp (Complex.I * θ) - z))) := by
  have hker : ∀ θ : ℝ, Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z) =
      ∑ k ∈ Finset.range N, (Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) * z ^ k +
        z ^ N * ((Complex.exp (Complex.I * θ)) ^ (1 - (N : ℤ)) /
          (Complex.exp (Complex.I * θ) - z)) := fun θ ↦ by
    set ζ : ℂ := Complex.exp (Complex.I * θ)
    have hζ0 : ζ ≠ 0 := exp_I_mul_ne_zero' θ
    have hne : ζ - z ≠ 0 := exp_I_mul_sub_ne_zero' hz θ
    have hgeom : (∑ k ∈ Finset.range N, ζ ^ (-(k : ℤ)) * z ^ k) * (ζ - z) =
        ζ - z ^ N * ζ ^ (1 - (N : ℤ)) := by
      clear hcoeff
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        rw [show (1 - ((n + 1 : ℕ) : ℤ)) = -((n : ℤ)) by omega,
          show (1 - (n : ℤ)) = -((n : ℤ)) + 1 by omega, zpow_add₀ hζ0, zpow_one]
        ring
    apply mul_right_cancel₀ hne
    rw [div_mul_cancel₀ _ hne, add_mul, hgeom, mul_assoc (z ^ N), div_mul_cancel₀ _ hne]
    ring
  have hf_int : ∀ k : ℕ, IntervalIntegrable (fun θ : ℝ ↦
      f (Complex.exp (Complex.I * θ)) * ((Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) * z ^ k))
      volume 0 (2 * Real.pi) := fun k ↦ by
    have hf' : IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))
        volume 0 (2 * Real.pi) :=
      (circleIntegrable_def f 0 1).mp hf |>.congr fun θ _ ↦ by rw [circleMap_zero_one_eq_exp']
    exact hf'.mul_continuousOn ((continuous_exp_I_mul''.zpow₀ _ fun θ ↦
      Or.inl (exp_I_mul_ne_zero' θ)).mul continuous_const).continuousOn
  have hrem_int : IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) *
      (z ^ N * ((Complex.exp (Complex.I * θ)) ^ (1 - (N : ℤ)) /
        (Complex.exp (Complex.I * θ) - z)))) volume 0 (2 * Real.pi) := by
    have hf' : IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))
        volume 0 (2 * Real.pi) :=
      (circleIntegrable_def f 0 1).mp hf |>.congr fun θ _ ↦ by rw [circleMap_zero_one_eq_exp']
    exact hf'.mul_continuousOn (continuous_const.mul
      ((continuous_exp_I_mul''.zpow₀ _ fun θ ↦ Or.inl (exp_I_mul_ne_zero' θ)).div
        (continuous_exp_I_mul''.sub continuous_const)
        (exp_I_mul_sub_ne_zero' hz))).continuousOn
  have hsum_int : IntervalIntegrable (fun θ : ℝ ↦ ∑ k ∈ Finset.range N,
      f (Complex.exp (Complex.I * θ)) * ((Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) * z ^ k))
      volume 0 (2 * Real.pi) :=
    (IntervalIntegrable.sum (Finset.range N) fun k _ ↦ hf_int k).congr fun θ _ ↦
      Finset.sum_apply θ _ _
  have hsplit : circleCauchyTransform f z =
      (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ k ∈ Finset.range N, f (Complex.exp (Complex.I * θ)) *
          ((Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) * z ^ k))) +
      (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Complex.exp (Complex.I * θ)) * (z ^ N *
          ((Complex.exp (Complex.I * θ)) ^ (1 - (N : ℤ)) /
            (Complex.exp (Complex.I * θ) - z)))) := by
    rw [circleCauchyTransform_def, ← mul_add, ← intervalIntegral.integral_add hsum_int hrem_int]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hker θ, mul_add, Finset.mul_sum]
  have hsum_zero : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑ k ∈ Finset.range N, f (Complex.exp (Complex.I * θ)) *
        ((Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) * z ^ k)) = 0 := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ hf_int k, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt := Finset.mem_range.mp hk
    have hcoeff0 := hcoeff k hklt
    rw [circleFourierCoeff_def] at hcoeff0
    have h2pi : (2 * Real.pi : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) = 0 :=
      (mul_eq_zero.mp hcoeff0).resolve_left h2pi
    rw [show (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) *
        ((Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) * z ^ k)) =
        fun θ : ℝ ↦ z ^ k * (f (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ)) ^ (-(k : ℤ))) by ext θ; ring,
      intervalIntegral.integral_const_mul, hint0, mul_zero, mul_zero]
  rw [hsplit, hsum_zero, zero_add]
  rw [show (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) * (z ^ N *
      ((Complex.exp (Complex.I * θ)) ^ (1 - (N : ℤ)) / (Complex.exp (Complex.I * θ) - z)))) =
      fun θ : ℝ ↦ z ^ N * (f (Complex.exp (Complex.I * θ)) *
        ((Complex.exp (Complex.I * θ)) ^ (1 - (N : ℤ)) / (Complex.exp (Complex.I * θ) - z)))
    by ext θ; ring, intervalIntegral.integral_const_mul]; ring

/-- If `c_k(f) = 0` for all `k < N`, then `circleCauchyTransform f z = O(z ^ N)` as `z → 0`. -/
theorem isBigO_circleCauchyTransform_ball_of_coeff_eq_zero {f : ℂ → ℂ}
    (hf : ContinuousOn f (sphere 0 1)) {N : ℕ}
    (hcoeff : ∀ k : ℕ, k < N → circleFourierCoeff f k = 0) :
    circleCauchyTransform f =O[𝓝 (0 : ℂ)] (fun z ↦ z ^ N) := by
  have hci : CircleIntegrable f 0 1 := hf.circleIntegrable (by norm_num)
  have hcont := continuous_comp_exp_I_mul_of_continuousOn hf
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hcont.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, by positivity⟩)
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * M, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  rw [mem_ball_zero_iff] at hz
  have hns : z ∉ sphere (0 : ℂ) 1 := by simp [(by linarith : ‖z‖ ≠ 1)]
  rw [circleCauchyTransform_eq_mul_pow_of_coeff_eq_zero hci hcoeff hns, norm_mul, norm_mul,
    norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hbd : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * θ)) *
      ((Complex.exp (Complex.I * θ)) ^ (1 - (N : ℤ)) /
        (Complex.exp (Complex.I * θ) - z))‖ ≤ (2 * Real.pi) * (2 * M) := by
    calc _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (Complex.exp (Complex.I * θ)) *
            ((Complex.exp (Complex.I * θ)) ^ (1 - (N : ℤ)) /
              (Complex.exp (Complex.I * θ) - z))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * M) := by
          refine intervalIntegral.integral_mono_on (by positivity)
            ((hcont.mul ((continuous_exp_I_mul''.zpow₀ _ fun θ ↦
              Or.inl (exp_I_mul_ne_zero' θ)).div
              (continuous_exp_I_mul''.sub continuous_const)
              (exp_I_mul_sub_ne_zero' hns))).norm.intervalIntegrable _ _)
            intervalIntegrable_const fun θ hθ ↦ ?_
          rw [norm_mul, norm_div, norm_zpow, norm_exp_I_mul'', one_zpow, one_div]
          have hden : 1 / 2 ≤ ‖Complex.exp (Complex.I * θ) - z‖ := by
            have := norm_sub_norm_le (Complex.exp (Complex.I * θ)) z
            rw [norm_exp_I_mul''] at this; linarith
          have hinv : ‖Complex.exp (Complex.I * θ) - z‖⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          calc ‖f (Complex.exp (Complex.I * θ))‖ * ‖Complex.exp (Complex.I * θ) - z‖⁻¹
              ≤ M * 2 := mul_le_mul (hM θ hθ) hinv (by positivity) hM0
            _ = 2 * M := by ring
      _ = (2 * Real.pi) * (2 * M) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  calc ‖z ^ N‖ * ((2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), _‖)
      ≤ ‖z ^ N‖ * ((2 * Real.pi)⁻¹ * ((2 * Real.pi) * (2 * M))) := by gcongr
    _ = 2 * M * ‖z ^ N‖ := by field_simp [Real.pi_pos.ne']
where
  continuous_comp_exp_I_mul_of_continuousOn {f : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 1)) :
      Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) :=
    hf.comp_continuous continuous_exp_I_mul'' exp_I_mul_mem_sphere''

/-- Exact remainder expansion at `∞` for `circleCauchyTransform`: if `c_{-(k+1)}(f) = 0` for
`k < N`, then `circleCauchyTransform f z` equals
`z ^ (-(N : ℤ)) * ((2π)⁻¹ ∫_0^{2π} f(e^{iθ}) e^{i(N+1)θ} / (e^{iθ} - z) dθ)`
for all `z ∉ sphere 0 1` with `z ≠ 0`. -/
theorem circleCauchyTransform_eq_zpow_mul_of_coeff_eq_zero {f : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) {N : ℕ}
    (hcoeff : ∀ k : ℕ, k < N → circleFourierCoeff f (-((k + 1 : ℕ) : ℤ)) = 0)
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (hz0 : z ≠ 0) :
    circleCauchyTransform f z =
      z ^ (-(N : ℤ)) * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Complex.exp (Complex.I * θ)) *
          ((Complex.exp (Complex.I * θ)) ^ ((N + 1 : ℕ) : ℤ) /
            (Complex.exp (Complex.I * θ) - z))) := by
  have hker : ∀ θ : ℝ, Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z) =
      -∑ k ∈ Finset.range N, (Complex.exp (Complex.I * θ)) ^ ((k + 1 : ℕ) : ℤ) *
        z ^ (-((k + 1 : ℕ) : ℤ)) +
      z ^ (-(N : ℤ)) * ((Complex.exp (Complex.I * θ)) ^ ((N + 1 : ℕ) : ℤ) /
        (Complex.exp (Complex.I * θ) - z)) := fun θ ↦ by
    set ζ : ℂ := Complex.exp (Complex.I * θ)
    have hne : ζ - z ≠ 0 := exp_I_mul_sub_ne_zero' hz θ
    have hgeom : (∑ k ∈ Finset.range N, ζ ^ ((k + 1 : ℕ) : ℤ) * z ^ (-((k + 1 : ℕ) : ℤ))) *
        (ζ - z) = z ^ (-(N : ℤ)) * ζ ^ ((N + 1 : ℕ) : ℤ) - ζ := by
      clear hcoeff
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
          pow_succ z n, pow_succ ζ (n + 1), pow_succ ζ n]
        field_simp [hz0]; ring
    apply mul_right_cancel₀ hne
    rw [div_mul_cancel₀ _ hne, add_mul, neg_mul, hgeom, mul_assoc (z ^ (-(N : ℤ))),
      div_mul_cancel₀ _ hne]
    ring
  have hf_int : ∀ k : ℕ, IntervalIntegrable (fun θ : ℝ ↦
      f (Complex.exp (Complex.I * θ)) * (-(Complex.exp (Complex.I * θ)) ^ ((k + 1 : ℕ) : ℤ) *
        z ^ (-((k + 1 : ℕ) : ℤ)))) volume 0 (2 * Real.pi) := fun k ↦ by
    have hf' : IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))
        volume 0 (2 * Real.pi) :=
      (circleIntegrable_def f 0 1).mp hf |>.congr fun θ _ ↦ by rw [circleMap_zero_one_eq_exp']
    exact hf'.mul_continuousOn (((continuous_exp_I_mul''.zpow₀ _ fun θ ↦
      Or.inl (exp_I_mul_ne_zero' θ)).neg).mul continuous_const).continuousOn
  have hrem_int : IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) *
      (z ^ (-(N : ℤ)) * ((Complex.exp (Complex.I * θ)) ^ ((N + 1 : ℕ) : ℤ) /
        (Complex.exp (Complex.I * θ) - z)))) volume 0 (2 * Real.pi) := by
    have hf' : IntervalIntegrable (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))
        volume 0 (2 * Real.pi) :=
      (circleIntegrable_def f 0 1).mp hf |>.congr fun θ _ ↦ by rw [circleMap_zero_one_eq_exp']
    exact hf'.mul_continuousOn (continuous_const.mul
      ((continuous_exp_I_mul''.zpow₀ _ fun θ ↦ Or.inl (exp_I_mul_ne_zero' θ)).div
        (continuous_exp_I_mul''.sub continuous_const)
        (exp_I_mul_sub_ne_zero' hz))).continuousOn
  have hsum_int : IntervalIntegrable (fun θ : ℝ ↦ ∑ k ∈ Finset.range N,
      f (Complex.exp (Complex.I * θ)) * (-(Complex.exp (Complex.I * θ)) ^ ((k + 1 : ℕ) : ℤ) *
        z ^ (-((k + 1 : ℕ) : ℤ)))) volume 0 (2 * Real.pi) :=
    (IntervalIntegrable.sum (Finset.range N) fun k _ ↦ hf_int k).congr fun θ _ ↦
      Finset.sum_apply θ _ _
  have hsplit : circleCauchyTransform f z =
      (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ k ∈ Finset.range N, f (Complex.exp (Complex.I * θ)) *
          (-(Complex.exp (Complex.I * θ)) ^ ((k + 1 : ℕ) : ℤ) *
            z ^ (-((k + 1 : ℕ) : ℤ))))) +
      (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Complex.exp (Complex.I * θ)) * (z ^ (-(N : ℤ)) *
          ((Complex.exp (Complex.I * θ)) ^ ((N + 1 : ℕ) : ℤ) /
            (Complex.exp (Complex.I * θ) - z)))) := by
    rw [circleCauchyTransform_def, ← mul_add, ← intervalIntegral.integral_add hsum_int hrem_int]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hker θ, mul_add, ← Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_zero : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑ k ∈ Finset.range N, f (Complex.exp (Complex.I * θ)) *
        (-(Complex.exp (Complex.I * θ)) ^ ((k + 1 : ℕ) : ℤ) *
          z ^ (-((k + 1 : ℕ) : ℤ)))) = 0 := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ hf_int k, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt := Finset.mem_range.mp hk
    have hcoeff0 := hcoeff k hklt
    rw [circleFourierCoeff_def, neg_neg] at hcoeff0
    have h2pi : (2 * Real.pi : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ ((k + 1 : ℕ) : ℤ) = 0 :=
      (mul_eq_zero.mp hcoeff0).resolve_left h2pi
    rw [show (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) *
        (-(Complex.exp (Complex.I * θ)) ^ ((k + 1 : ℕ) : ℤ) * z ^ (-((k + 1 : ℕ) : ℤ)))) =
        fun θ : ℝ ↦ -(z ^ (-((k + 1 : ℕ) : ℤ))) * (f (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ)) ^ ((k + 1 : ℕ) : ℤ)) by ext θ; ring,
      intervalIntegral.integral_const_mul, hint0, mul_zero, mul_zero]
  rw [hsplit, hsum_zero, zero_add]
  rw [show (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) * (z ^ (-(N : ℤ)) *
      ((Complex.exp (Complex.I * θ)) ^ ((N + 1 : ℕ) : ℤ) /
        (Complex.exp (Complex.I * θ) - z)))) =
      fun θ : ℝ ↦ z ^ (-(N : ℤ)) * (f (Complex.exp (Complex.I * θ)) *
        ((Complex.exp (Complex.I * θ)) ^ ((N + 1 : ℕ) : ℤ) /
          (Complex.exp (Complex.I * θ) - z))) by ext θ; ring,
    intervalIntegral.integral_const_mul]; ring

/-- If `c_{-(k+1)}(f) = 0` for all `k < N`, then `circleCauchyTransform f z = O(z ^ (-(N + 1 : ℤ)))`
as `z → ∞`. -/
theorem isBigO_circleCauchyTransform_cobounded_of_coeff_eq_zero {f : ℂ → ℂ}
    (hf : ContinuousOn f (sphere 0 1)) {N : ℕ}
    (hcoeff : ∀ k : ℕ, k < N → circleFourierCoeff f (-((k + 1 : ℕ) : ℤ)) = 0) :
    circleCauchyTransform f =O[cobounded ℂ] (fun z ↦ z ^ (-((N + 1 : ℕ) : ℤ))) := by
  have hci : CircleIntegrable f 0 1 := hf.circleIntegrable (by norm_num)
  have hcont : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) :=
    hf.comp_continuous continuous_exp_I_mul'' exp_I_mul_mem_sphere''
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hcont.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, by positivity⟩)
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * M, ?_⟩
  filter_upwards [isBounded_def.mp
    (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ℂ) 2))] with z hz
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hns : z ∉ sphere (0 : ℂ) 1 := by simp [(by linarith : ‖z‖ ≠ 1)]
  rw [circleCauchyTransform_eq_zpow_mul_of_coeff_eq_zero hci hcoeff hns hz0, norm_mul, norm_mul,
    norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hbd : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * θ)) *
      ((Complex.exp (Complex.I * θ)) ^ ((N + 1 : ℕ) : ℤ) /
        (Complex.exp (Complex.I * θ) - z))‖ ≤ (2 * Real.pi) * (2 * M / ‖z‖) := by
    calc _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (Complex.exp (Complex.I * θ)) *
            ((Complex.exp (Complex.I * θ)) ^ ((N + 1 : ℕ) : ℤ) /
              (Complex.exp (Complex.I * θ) - z))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * M / ‖z‖) := by
          refine intervalIntegral.integral_mono_on (by positivity)
            ((hcont.mul ((continuous_exp_I_mul''.zpow₀ _ fun θ ↦
              Or.inl (exp_I_mul_ne_zero' θ)).div
              (continuous_exp_I_mul''.sub continuous_const)
              (exp_I_mul_sub_ne_zero' hns))).norm.intervalIntegrable _ _)
            intervalIntegrable_const fun θ hθ ↦ ?_
          rw [norm_mul, norm_div, norm_zpow, norm_exp_I_mul'', one_zpow, one_div]
          have hden : ‖z‖ / 2 ≤ ‖Complex.exp (Complex.I * θ) - z‖ := by
            have := norm_sub_norm_le z (Complex.exp (Complex.I * θ))
            rw [norm_sub_rev, norm_exp_I_mul''] at this; linarith
          have hinv : ‖Complex.exp (Complex.I * θ) - z‖⁻¹ ≤ 2 / ‖z‖ := by
            rw [inv_le_comm₀ (norm_pos_iff.mpr (exp_I_mul_sub_ne_zero' hns θ)) (by positivity)]
            calc (2 / ‖z‖)⁻¹ = ‖z‖ / 2 := by rw [inv_div]
              _ ≤ ‖Complex.exp (Complex.I * θ) - z‖ := hden
          calc ‖f (Complex.exp (Complex.I * θ))‖ * ‖Complex.exp (Complex.I * θ) - z‖⁻¹
              ≤ M * (2 / ‖z‖) := mul_le_mul (hM θ hθ) hinv (by positivity) hM0
            _ = 2 * M / ‖z‖ := by ring
      _ = (2 * Real.pi) * (2 * M / ‖z‖) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hnorm_zpow : ‖z ^ (-(N : ℤ))‖ * ‖z‖⁻¹ = ‖z ^ (-((N + 1 : ℕ) : ℤ))‖ := by
    rw [norm_zpow, norm_zpow, show (-((N + 1 : ℕ) : ℤ)) = -(N : ℤ) + (-1) by omega,
      zpow_add₀ (norm_pos_iff.mpr hz0).ne', zpow_neg_one]
  calc ‖z ^ (-(N : ℤ))‖ * ((2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), _‖)
      ≤ ‖z ^ (-(N : ℤ))‖ * ((2 * Real.pi)⁻¹ * ((2 * Real.pi) * (2 * M / ‖z‖))) := by gcongr
    _ = 2 * M * (‖z ^ (-(N : ℤ))‖ * ‖z‖⁻¹) := by field_simp [Real.pi_pos.ne']
    _ = 2 * M * ‖z ^ (-((N + 1 : ℕ) : ℤ))‖ := by rw [hnorm_zpow]

/-- Exact evaluation of `circleCauchyTransform` on a Laurent polynomial on `Metric.ball 0 1` and
`(Metric.closedBall 0 1)ᶜ`. -/
theorem circleCauchyTransform_laurentPoly (M : ℕ) (a : ℤ → ℂ) :
    (∀ z : ℂ, ‖z‖ < 1 →
      circleCauchyTransform (fun ζ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k) z =
        ∑ k ∈ Finset.range (M + 1), a k * z ^ k) ∧
    (∀ z : ℂ, 1 < ‖z‖ →
      circleCauchyTransform (fun ζ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k) z =
        -∑ k ∈ Finset.Icc 1 M, a (-(k : ℤ)) * z ^ (-(k : ℤ))) := by
  let P : ℂ → ℂ := fun ζ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k
  have hP_cont : ContinuousOn P (sphere 0 1) := by
    refine continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul
      (continuousOn_id.zpow₀ k fun ζ hζ ↦ Or.inl ?_)
    rw [mem_sphere_zero_iff_norm] at hζ
    exact norm_pos_iff.mp (by rw [id_eq, hζ]; exact zero_lt_one)
  have hP_int : CircleIntegrable P 0 1 := hP_cont.circleIntegrable (by norm_num)
  have hcoeff : ∀ n : ℤ, circleFourierCoeff P n =
      if n ∈ Finset.Icc (-(M : ℤ)) M then a n else 0 := fun n ↦ by
    rw [circleFourierCoeff_def]
    have hfun : (fun θ : ℝ ↦
        P (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-n)) =
        fun θ : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          a k * (Complex.exp (Complex.I * θ)) ^ (k - n) := by
      ext θ; simp only [P, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← zpow_add₀ (exp_I_mul_ne_zero' θ), sub_eq_add_neg]
    rw [hfun, integral_finset_sum_zpow]
    simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_zpow]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    by_cases hn : n ∈ Finset.Icc (-(M : ℤ)) M
    · rw [ite_eq_left hn, Finset.sum_eq_single n]
      · simp only [sub_self, ↓reduceIte]; field_simp [h2pi]
      · intro k _ hkn; simp [sub_ne_zero.mpr hkn]
      · exact fun h ↦ absurd hn h
    · rw [ite_eq_right hn, Finset.sum_eq_zero]
      · simp
      · intro k hk
        have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
        simp [sub_ne_zero.mpr hkn]
  constructor
  · intro z hz
    have hsum_eq : ∑ k ∈ Finset.range (M + 1), circleFourierCoeff P (k : ℤ) * z ^ k =
        ∑ k ∈ Finset.range (M + 1), a k * z ^ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      have hmem : (k : ℤ) ∈ Finset.Icc (-(M : ℤ)) M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hcoeff, ite_eq_left hmem]
    have hfin : HasSum (fun k : ℕ ↦ circleFourierCoeff P (k : ℤ) * z ^ k)
        (∑ k ∈ Finset.range (M + 1), a k * z ^ k) := by
      rw [← hsum_eq]
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      have hk' := Finset.mem_range.not.mp hk
      have hnot : (k : ℤ) ∉ Finset.Icc (-(M : ℤ)) M := by
        simp only [Finset.mem_Icc, not_and_or, not_le]; right; omega
      rw [hcoeff, ite_eq_right hnot, zero_mul]
    exact (hasSum_circleCauchyTransform_ball hP_cont hz).unique hfin
  · intro z hz
    rw [circleCauchyTransform_eq_exteriorHerglotz hP_int (by simp [hz.ne']),
      exteriorHerglotz_laurentPoly M a hz]
    simp [hcoeff]

end Series

/-! ### Hölder Algebra on `Metric.sphere 0 1`, Painlevé Gluing, and Jump Reconstruction -/

section HolderAndJump

/-- Constants are `α`-Hölder on `Metric.sphere 0 1`. -/
theorem holderOn_sphere_const (c : ℂ) (α : ℝ) :
    ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖c - c‖ ≤ 0 * ‖ζ - η‖ ^ α := by
  intro _ _ _ _; simp

/-- Sum of `α`-Hölder functions on `Metric.sphere 0 1` is `α`-Hölder on `Metric.sphere 0 1`. -/
theorem holderOn_sphere_add {f g : ℂ → ℂ} {α H₁ H₂ : ℝ}
    (hf : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H₁ * ‖ζ - η‖ ^ α)
    (hg : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖g ζ - g η‖ ≤ H₂ * ‖ζ - η‖ ^ α) :
    ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖(f ζ + g ζ) - (f η + g η)‖ ≤ (H₁ + H₂) * ‖ζ - η‖ ^ α := fun ζ hζ η hη ↦ by
  calc ‖(f ζ + g ζ) - (f η + g η)‖
      = ‖(f ζ - f η) + (g ζ - g η)‖ := by ring_nf
    _ ≤ ‖f ζ - f η‖ + ‖g ζ - g η‖ := norm_add_le _ _
    _ ≤ H₁ * ‖ζ - η‖ ^ α + H₂ * ‖ζ - η‖ ^ α := add_le_add (hf ζ hζ η hη) (hg ζ hζ η hη)
    _ = (H₁ + H₂) * ‖ζ - η‖ ^ α := by ring

/-- Negation of an `α`-Hölder function on `Metric.sphere 0 1` is `α`-Hölder on
`Metric.sphere 0 1`. -/
theorem holderOn_sphere_neg {f : ℂ → ℂ} {α H : ℝ}
    (hf : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖(-f ζ) - (-f η)‖ ≤ H * ‖ζ - η‖ ^ α := fun ζ hζ η hη ↦ by
  calc ‖(-f ζ) - (-f η)‖ = ‖f ζ - f η‖ := by
        rw [show (-f ζ) - (-f η) = -(f ζ - f η) by ring, norm_neg]
    _ ≤ H * ‖ζ - η‖ ^ α := hf ζ hζ η hη

/-- Difference of `α`-Hölder functions on `Metric.sphere 0 1` is `α`-Hölder on
`Metric.sphere 0 1`. -/
theorem holderOn_sphere_sub {f g : ℂ → ℂ} {α H₁ H₂ : ℝ}
    (hf : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H₁ * ‖ζ - η‖ ^ α)
    (hg : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖g ζ - g η‖ ≤ H₂ * ‖ζ - η‖ ^ α) :
    ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖(f ζ - g ζ) - (f η - g η)‖ ≤ (H₁ + H₂) * ‖ζ - η‖ ^ α := by
  simpa only [sub_eq_add_neg] using holderOn_sphere_add hf (holderOn_sphere_neg hg)

/-- Composition of an `α`-Hölder function on `Metric.sphere 0 1` with `ζ ↦ -ζ` is `α`-Hölder. -/
theorem holderOn_sphere_comp_neg {f : ℂ → ℂ} {α H : ℝ}
    (hf : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖f (-ζ) - f (-η)‖ ≤ H * ‖ζ - η‖ ^ α := fun ζ hζ η hη ↦ by
  have hζ' : -ζ ∈ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  have hη' : -η ∈ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hη
  calc ‖f (-ζ) - f (-η)‖ ≤ H * ‖(-ζ) - (-η)‖ ^ α := hf (-ζ) hζ' (-η) hη'
    _ = H * ‖ζ - η‖ ^ α := by
        rw [show (-ζ) - (-η) = -(ζ - η) by ring, norm_neg]

/-- Scalar multiple of an `α`-Hölder function on `Metric.sphere 0 1` is `α`-Hölder. -/
theorem holderOn_sphere_smul (c : ℂ) {f : ℂ → ℂ} {α H : ℝ}
    (hf : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖c * f ζ - c * f η‖ ≤ (‖c‖ * H) * ‖ζ - η‖ ^ α := fun ζ hζ η hη ↦ by
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf ζ hζ η hη) (norm_nonneg _)

/-- Product of two `α`-Hölder functions on `Metric.sphere 0 1` (`0 < α`) is `α`-Hölder on
`Metric.sphere 0 1`. -/
theorem holderOn_sphere_mul {f g : ℂ → ℂ} {α H₁ H₂ : ℝ} (hα : 0 < α)
    (hf : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H₁ * ‖ζ - η‖ ^ α)
    (hg : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖g ζ - g η‖ ≤ H₂ * ‖ζ - η‖ ^ α) :
    ∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖f ζ * g ζ - f η * g η‖ ≤ H * ‖ζ - η‖ ^ α := by
  have hfC := continuousOn_of_holder_sphere' hα hf
  have hgC := continuousOn_of_holder_sphere' hα hg
  obtain ⟨M₁, hM₁⟩ := isCompact_sphere (0 : ℂ) 1 |>.exists_bound_of_continuousOn hfC
  obtain ⟨M₂, hM₂⟩ := isCompact_sphere (0 : ℂ) 1 |>.exists_bound_of_continuousOn hgC
  have hM₁0 : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 1 (by simp))
  have hM₂0 : 0 ≤ M₂ := le_trans (norm_nonneg _) (hM₂ 1 (by simp))
  refine ⟨M₁ * H₂ + M₂ * H₁, fun ζ hζ η hη ↦ ?_⟩
  calc ‖f ζ * g ζ - f η * g η‖
      = ‖f ζ * (g ζ - g η) + (f ζ - f η) * g η‖ := by ring_nf
    _ ≤ ‖f ζ * (g ζ - g η)‖ + ‖(f ζ - f η) * g η‖ := norm_add_le _ _
    _ = ‖f ζ‖ * ‖g ζ - g η‖ + ‖f ζ - f η‖ * ‖g η‖ := by rw [norm_mul, norm_mul]
    _ ≤ M₁ * (H₂ * ‖ζ - η‖ ^ α) + (H₁ * ‖ζ - η‖ ^ α) * M₂ :=
        add_le_add (mul_le_mul (hM₁ ζ hζ) (hg ζ hζ η hη) (norm_nonneg _) hM₁0)
          (mul_le_mul (hf ζ hζ η hη) (hM₂ η hη) (norm_nonneg _)
            (mul_nonneg (holder_const_nonneg' hf) (Real.rpow_nonneg (norm_nonneg _) _)))
    _ = (M₁ * H₂ + M₂ * H₁) * ‖ζ - η‖ ^ α := by ring

/-- The identity map `ζ ↦ ζ` is `α`-Hölder on `Metric.sphere 0 1` for `0 < α ≤ 1`. -/
theorem holderOn_sphere_id {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖ζ - η‖ ≤ (2 : ℝ) ^ (1 - α) * ‖ζ - η‖ ^ α := fun ζ hζ η hη ↦ by
  by_cases hEq : ζ = η
  · subst hEq; simp [Real.zero_rpow hα.ne']
  · have hpos : 0 < ‖ζ - η‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
    have hle2 : ‖ζ - η‖ ≤ 2 := by
      have := norm_sub_le ζ η
      rw [mem_sphere_zero_iff_norm.mp hζ, mem_sphere_zero_iff_norm.mp hη] at this; linarith
    have h1a : 0 ≤ 1 - α := by linarith
    calc ‖ζ - η‖ = ‖ζ - η‖ ^ (1 - α) * ‖ζ - η‖ ^ α := by
          rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      _ ≤ (2 : ℝ) ^ (1 - α) * ‖ζ - η‖ ^ α := by
          gcongr

/-- Every complex polynomial `p : Polynomial ℂ` is `α`-Hölder on `Metric.sphere 0 1` for
`0 < α < 1`. -/
theorem holderOn_sphere_polynomial (p : Polynomial ℂ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖p.eval ζ - p.eval η‖ ≤ H * ‖ζ - η‖ ^ α := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨Hp, hp⟩ := ihp
    obtain ⟨Hq, hq⟩ := ihq
    refine ⟨Hp + Hq, fun ζ hζ η hη ↦ ?_⟩
    simpa only [Polynomial.eval_add] using holderOn_sphere_add hp hq ζ hζ η hη
  | monomial n a =>
    suffices hpow : ∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
        ‖ζ ^ n - η ^ n‖ ≤ H * ‖ζ - η‖ ^ α by
      obtain ⟨Hn, hn⟩ := hpow
      refine ⟨‖a‖ * Hn, fun ζ hζ η hη ↦ ?_⟩
      simpa only [Polynomial.eval_monomial, mul_comm] using
        holderOn_sphere_smul a hn ζ hζ η hη
    induction n with
    | zero => exact ⟨0, fun ζ _ η _ ↦ by simp⟩
    | succ k ih =>
      obtain ⟨Hk, hk⟩ := ih
      simpa only [pow_succ'] using holderOn_sphere_mul hα (holderOn_sphere_id hα hα1.le) hk

/-- Every integer power `ζ ↦ ζ ^ k` is `α`-Hölder on `Metric.sphere 0 1` for `0 < α < 1`. -/
theorem holderOn_sphere_zpow (k : ℤ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖ζ ^ k - η ^ k‖ ≤ H * ‖ζ - η‖ ^ α := by
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Polynomial.eval_X_pow] using
      holderOn_sphere_polynomial (Polynomial.X ^ n) hα hα1
  | negSucc n =>
    obtain ⟨H, hH⟩ := holderOn_sphere_polynomial (Polynomial.X ^ (n + 1)) hα hα1
    refine ⟨H, fun ζ hζ η hη ↦ ?_⟩
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hη1 : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ1]; exact zero_lt_one)
    have hη0 : η ≠ 0 := norm_pos_iff.mp (by rw [hη1]; exact zero_lt_one)
    have hdiff : ζ ^ Int.negSucc n - η ^ Int.negSucc n =
        (η ^ (n + 1) - ζ ^ (n + 1)) / (ζ ^ (n + 1) * η ^ (n + 1)) := by
      rw [zpow_negSucc]; rw [zpow_negSucc]; field_simp [hζ0, hη0]
    rw [hdiff, norm_div, norm_mul, norm_pow, norm_pow, hζ1, hη1, one_pow, mul_one, div_one,
      norm_sub_rev]
    simpa only [Polynomial.eval_X_pow] using hH ζ hζ η hη

/-- **Circle Painlevé gluing**: if `F : ℂ → E` (into a complex Banach space `E`) is holomorphic on
`(Metric.sphere 0 1)ᶜ`, extends continuously via `Fp` to `Metric.closedBall 0 1` and `Fm` to
`(Metric.ball 0 1)ᶜ`, and satisfies `Fp = Fm` on `Metric.sphere 0 1`, then the glued function
`G z := if ‖z‖ ≤ 1 then Fp z else Fm z` is entire on `ℂ` and equals `F` on
`(Metric.sphere 0 1)ᶜ`. -/
theorem differentiable_piecewise_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F Fp Fm : ℂ → E}
    (hF : DifferentiableOn ℂ F (sphere (0 : ℂ) 1)ᶜ)
    (hFp_cont : ContinuousOn Fp (closedBall (0 : ℂ) 1)) (hFp_eq : EqOn Fp F (ball (0 : ℂ) 1))
    (hFm_cont : ContinuousOn Fm (ball (0 : ℂ) 1)ᶜ)
    (hFm_eq : EqOn Fm F (closedBall (0 : ℂ) 1)ᶜ)
    (hjump : EqOn Fp Fm (sphere (0 : ℂ) 1)) :
    let G : ℂ → E := fun z ↦ if ‖z‖ ≤ 1 then Fp z else Fm z
    Differentiable ℂ G ∧ EqOn G F (sphere (0 : ℂ) 1)ᶜ := by
  intro G
  have hGp : EqOn G Fp (closedBall (0 : ℂ) 1) := fun z hz ↦ by
    simp only [G]; exact ite_eq_left (mem_closedBall_zero_iff.mp hz)
  have hGm : EqOn G Fm (ball (0 : ℂ) 1)ᶜ := fun z hz ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
    simp only [G]
    split_ifs with h
    · exact hjump (mem_sphere_zero_iff_norm.mpr (le_antisymm h hz))
    · rfl
  have hG_cont : Continuous G := by
    rw [← continuousOn_univ]
    have hcov : closedBall (0 : ℂ) 1 ∪ (ball (0 : ℂ) 1)ᶜ = univ := by
      ext z
      simp only [mem_union, mem_closedBall_zero_iff, mem_compl_iff, mem_ball_zero_iff, not_lt,
        mem_univ, iff_true]
      exact le_total ‖z‖ 1
    rw [← hcov]
    exact (hFp_cont.congr hGp).union_of_isClosed (hFm_cont.congr hGm)
      isClosed_closedBall isOpen_ball.isClosed_compl
  have hG_off : EqOn G F (sphere (0 : ℂ) 1)ᶜ := fun z hz ↦ by
    rw [mem_compl_iff, mem_sphere_zero_iff_norm] at hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [hGp (mem_closedBall_zero_iff.mpr hlt.le), hFp_eq (mem_ball_zero_iff.mpr hlt)]
    · rw [hGm (by rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact hgt.le),
        hFm_eq (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hgt)]
  have hG_diff_off : DifferentiableOn ℂ G (univ \ sphere (0 : ℂ) 1) := by
    rw [show (univ \ sphere (0 : ℂ) 1 : Set ℂ) = (sphere (0 : ℂ) 1)ᶜ by ext z; simp]
    exact hF.congr hG_off
  have hG_entire : DifferentiableOn ℂ G univ :=
    TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_sphere
      isOpen_univ hG_cont.continuousOn hG_diff_off
  exact ⟨differentiableOn_univ.mp hG_entire, hG_off⟩

/-- **Scalar circle jump reconstruction**: if `G : ℂ → ℂ` is holomorphic on `(Metric.sphere 0 1)ᶜ`
with continuous extensions `Gp` on `Metric.closedBall 0 1` and `Gm` on `(Metric.ball 0 1)ᶜ`
satisfying `Gp η - Gm η = Δ η` on `Metric.sphere 0 1` for an `α`-Hölder function `Δ` (`α ∈ (0, 1)`)
and `G z → 0` at `∞`, then `G z = circleCauchyTransform Δ z` on `(Metric.sphere 0 1)ᶜ`. -/
theorem eqOn_circleCauchyTransform_of_jump {G Gp Gm Δ : ℂ → ℂ} {α H : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (hΔ : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖Δ ζ - Δ η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hG : DifferentiableOn ℂ G (sphere (0 : ℂ) 1)ᶜ)
    (hGp_cont : ContinuousOn Gp (closedBall (0 : ℂ) 1)) (hGp_eq : EqOn Gp G (ball (0 : ℂ) 1))
    (hGm_cont : ContinuousOn Gm (ball (0 : ℂ) 1)ᶜ) (hGm_eq : EqOn Gm G (closedBall (0 : ℂ) 1)ᶜ)
    (hjump : ∀ η ∈ sphere (0 : ℂ) 1, Gp η - Gm η = Δ η)
    (hinf : Tendsto G (cobounded ℂ) (nhds 0)) :
    EqOn G (circleCauchyTransform Δ) (sphere (0 : ℂ) 1)ᶜ := by
  have hΔC := continuousOn_of_holder_sphere' hα hΔ
  have hci := circleIntegrable_of_holder' hα hΔ
  let D : ℂ → ℂ := fun z ↦ G z - circleCauchyTransform Δ z
  let Dp : ℂ → ℂ := fun z ↦ Gp z - circleCauchyExtPlus Δ z
  let Dm : ℂ → ℂ := fun z ↦ Gm z - circleCauchyExtMinus Δ z
  have hD_diff : DifferentiableOn ℂ D (sphere (0 : ℂ) 1)ᶜ :=
    hG.sub (differentiableOn_circleCauchyTransform_compl_sphere hci)
  have hDp_cont : ContinuousOn Dp (closedBall (0 : ℂ) 1) :=
    hGp_cont.sub (continuousOn_circleCauchyExtPlus hα hα1 hΔ)
  have hDm_cont : ContinuousOn Dm (ball (0 : ℂ) 1)ᶜ :=
    hGm_cont.sub (continuousOn_circleCauchyExtMinus hα hα1 hΔ)
  have hDp_eq : EqOn Dp D (ball (0 : ℂ) 1) := fun z hz ↦ by
    simp only [Dp, D, hGp_eq hz, circleCauchyExtPlus_of_norm_lt_one Δ (mem_ball_zero_iff.mp hz)]
  have hDm_eq : EqOn Dm D (closedBall (0 : ℂ) 1)ᶜ := fun z hz ↦ by
    have hzgt : 1 < ‖z‖ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz; exact hz
    simp only [Dm, D, hGm_eq hz, circleCauchyExtMinus_of_one_lt_norm Δ hzgt]
  have hDjump : EqOn Dp Dm (sphere (0 : ℂ) 1) := fun η hη ↦ by
    have hη1 : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
    simp only [Dp, Dm, circleCauchyExtPlus_of_one_le_norm Δ hη1.ge,
      circleCauchyExtMinus_of_norm_le_one Δ hη1.le]
    have h1 := circleCauchyBdryPlus_sub_circleCauchyBdryMinus hα hα1 hΔ hη
    have h2 := hjump η hη
    linear_combination h2 - h1
  obtain ⟨hE_diff, hE_off⟩ := differentiable_piecewise_sphere hD_diff hDp_cont hDp_eq hDm_cont
    hDm_eq hDjump
  let E : ℂ → ℂ := fun z ↦ if ‖z‖ ≤ 1 then Dp z else Dm z
  have hD_lim : Tendsto D (cobounded ℂ) (nhds 0) := by
    simpa only [sub_zero] using hinf.sub (tendsto_circleCauchyTransform_cobounded hΔC)
  have hE_lim : Tendsto E (cocompact ℂ) (nhds 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine hD_lim.congr' ?_
    filter_upwards [isBounded_def.mp
      (isBounded_sphere : Bornology.IsBounded (sphere (0 : ℂ) 1))] with z hz
    exact (hE_off hz).symm
  intro z hz
  have hEz0 : E z = 0 := hE_diff.apply_eq_of_tendsto_cocompact z hE_lim
  have hDz0 : D z = 0 := (hE_off hz).symm.trans hEz0
  exact sub_eq_zero.mp hDz0

/-- If `F : ℂ → ℂ` is holomorphic on `(Metric.sphere 0 1)ᶜ`, has continuous extensions agreeing
across `Metric.sphere 0 1`, and tends to `0` at `∞`, then `F` vanishes identically on
`(Metric.sphere 0 1)ᶜ`. -/
theorem eq_zero_of_circle_no_jump {F Fp Fm : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (sphere (0 : ℂ) 1)ᶜ)
    (hFp_cont : ContinuousOn Fp (closedBall (0 : ℂ) 1)) (hFp_eq : EqOn Fp F (ball (0 : ℂ) 1))
    (hFm_cont : ContinuousOn Fm (ball (0 : ℂ) 1)ᶜ) (hFm_eq : EqOn Fm F (closedBall (0 : ℂ) 1)ᶜ)
    (hjump : EqOn Fp Fm (sphere (0 : ℂ) 1))
    (hinf : Tendsto F (cobounded ℂ) (nhds 0)) :
    EqOn F 0 (sphere (0 : ℂ) 1)ᶜ := by
  have h := eqOn_circleCauchyTransform_of_jump (G := F) (Gp := Fp) (Gm := Fm) (Δ := 0)
    (α := 1 / 2) (H := 0) (by norm_num) (by norm_num) (fun _ _ _ _ ↦ by simp)
    hF hFp_cont hFp_eq hFm_cont hFm_eq (fun η hη ↦ sub_eq_zero.mpr (hjump hη)) hinf
  intro z hz
  rw [h hz, circleCauchyTransform_def]
  simp

end HolderAndJump

end Complex
