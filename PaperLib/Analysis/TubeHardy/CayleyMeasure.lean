/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.TubeHardy.PolydiscBoundary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Tube–Polydisc Cayley Maps and Weighted Lebesgue–Haar Pullback Measure

This module provides the coordinatewise upper-half-plane–to–polydisc Cayley transform
$\beta(z) = (i - z)/(i + z)$ and proves the exact Jacobian pushforward identity between the
normalized Haar measure `polydiscTorusMeasure n` on $\mathbb{T}^n$ and Lebesgue measure on
$\mathbb{R}^n$ weighted by $\prod_{i=1}^n (\pi (1 + x_i^2))^{-1}$:

1. **Cayley maps**: `Complex.cayleyUHP`, `Complex.cayleyDisc`, `Complex.tubeCayley`,
   `Complex.tubeCayleyInv`, algebraic/holomorphic properties, and the boundary identity
   `Complex.cayleyUHP_ofReal_eq_circleChar`.
2. **Boundary Jacobian and measure transport**: `Complex.realToTorus`, `Complex.torusToReal`,
   `Complex.cayleyWeightNN`, `Complex.measurableEmbedding_realToTorus`,
   `Complex.measurePreserving_realToTorus`, `Complex.ae_polydiscTorusMeasure_iff_ae_real`,
   `Complex.integrable_polydiscTorusMeasure_iff`, and `Complex.integral_polydiscTorusMeasure_eq`.

## References

* Guantie Deng, Haichou Li, Tao Qian, *Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for
  $0<p<1$ with Rational Approximation*, arXiv:1711.04918 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### 1. Cayley Maps and Algebraic/Holomorphic Identities -/

section CayleyMaps

/-- Upper-half-plane Cayley map `z ↦ (i - z) / (i + z)` sending `ℂ₊` onto `𝔻`. -/
noncomputable def cayleyUHP (z : ℂ) : ℂ :=
  (Complex.I - z) / (Complex.I + z)

/-- Disc inverse Cayley map `w ↦ i * (1 - w) / (1 + w)` sending `𝔻` onto `ℂ₊`. -/
noncomputable def cayleyDisc (w : ℂ) : ℂ :=
  Complex.I * (1 - w) / (1 + w)

/-- Coordinatewise Cayley map from `ℂⁿ` to `ℂⁿ`. -/
noncomputable def tubeCayley {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ cayleyUHP (z i)

/-- Coordinatewise inverse Cayley map from `ℂⁿ` to `ℂⁿ`. -/
noncomputable def tubeCayleyInv {n : ℕ} (w : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ cayleyDisc (w i)

theorem cayleyUHP_def (z : ℂ) : cayleyUHP z = (Complex.I - z) / (Complex.I + z) := rfl

theorem cayleyDisc_def (w : ℂ) : cayleyDisc w = Complex.I * (1 - w) / (1 + w) := rfl

@[simp] theorem tubeCayley_apply {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    tubeCayley z i = cayleyUHP (z i) := rfl

@[simp] theorem tubeCayleyInv_apply {n : ℕ} (w : Fin n → ℂ) (i : Fin n) :
    tubeCayleyInv w i = cayleyDisc (w i) := rfl

private lemma add_I_ne_zero_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : Complex.I + z ≠ 0 := by
  simpa [add_comm] using TauCeti.add_I_ne_zero_of_im_nonneg hz

theorem one_add_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := by
  intro h
  have h1 : w = -1 := eq_neg_of_add_eq_zero_right h
  rw [h1, norm_neg, norm_one] at hw
  exact lt_irrefl 1 hw

theorem one_add_mem_slitPlane_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    1 + w ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : -‖w‖ ≤ w.re := neg_le_of_abs_le (Complex.abs_re_le_norm w)
  simp only [add_re, one_re]
  linarith

theorem one_add_reg_mem_slitPlane {w : ℂ} (hw : ‖w‖ ≤ 1) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    1 + w + (η : ℂ) * (1 - w) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : -1 ≤ w.re := by
    have := Complex.abs_re_le_norm w
    linarith [abs_le.mp (this.trans hw)]
  have hcalc : (1 + w + (η : ℂ) * (1 - w)).re = (1 - η) * (1 + w.re) + 2 * η := by
    simp only [add_re, sub_re, one_re, mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    ring
  rw [hcalc]
  have h1 : 0 ≤ (1 - η) * (1 + w.re) := mul_nonneg (sub_nonneg.mpr hη1.le) (by linarith)
  linarith

theorem norm_cayleyUHP_lt_one_iff {z : ℂ} (hz : Complex.I + z ≠ 0) :
    ‖cayleyUHP z‖ < 1 ↔ 0 < z.im := by
  have hrew : cayleyUHP z = -((z - Complex.I) / (z + Complex.I)) := by
    rw [cayleyUHP_def]
    have hz' : z + Complex.I ≠ 0 := by rwa [add_comm]
    field_simp [hz, hz']; ring
  rw [hrew, norm_neg]
  exact TauCeti.norm_sub_I_div_add_I_lt_one_iff (by rwa [add_comm])

theorem norm_cayleyUHP_le_one_iff {z : ℂ} (hz : Complex.I + z ≠ 0) :
    ‖cayleyUHP z‖ ≤ 1 ↔ 0 ≤ z.im := by
  have hrew : cayleyUHP z = -((z - Complex.I) / (z + Complex.I)) := by
    rw [cayleyUHP_def]
    have hz' : z + Complex.I ≠ 0 := by rwa [add_comm]
    field_simp [hz, hz']; ring
  rw [hrew, norm_neg]
  exact TauCeti.norm_sub_I_div_add_I_le_one_iff (by rwa [add_comm])

theorem one_add_cayleyUHP {z : ℂ} (hz : Complex.I + z ≠ 0) :
    1 + cayleyUHP z = 2 * Complex.I / (Complex.I + z) := by
  rw [cayleyUHP_def]; field_simp [hz]; ring

theorem one_sub_cayleyUHP {z : ℂ} (hz : Complex.I + z ≠ 0) :
    1 - cayleyUHP z = 2 * z / (Complex.I + z) := by
  rw [cayleyUHP_def]; field_simp [hz]; ring

theorem one_add_reg_cayleyUHP {z : ℂ} (hz : Complex.I + z ≠ 0) (η : ℝ) :
    1 + cayleyUHP z + (η : ℂ) * (1 - cayleyUHP z) =
      2 * (Complex.I + (η : ℂ) * z) / (Complex.I + z) := by
  rw [cayleyUHP_def]; field_simp [hz]; ring

theorem one_add_cayleyUHP_ofReal_mem_slitPlane (x : ℝ) :
    1 + cayleyUHP (x : ℂ) ∈ Complex.slitPlane := by
  have hx : Complex.I + (x : ℂ) ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  rw [one_add_cayleyUHP hx]
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : (2 * Complex.I / (Complex.I + (x : ℂ))).re = 2 / (1 + x ^ 2) := by
    rw [Complex.div_re]
    have h1re : (2 * Complex.I).re = 0 := by simp
    have h1im : (2 * Complex.I).im = 2 := by simp
    have h2re : (Complex.I + (x : ℂ)).re = x := by simp
    have h2im : (Complex.I + (x : ℂ)).im = 1 := by simp
    have hns : Complex.normSq (Complex.I + (x : ℂ)) = 1 + x ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [h1re, h1im, h2re, h2im, hns]
    ring
  rw [hre]
  positivity

theorem cayleyDisc_cayleyUHP {z : ℂ} (hz : Complex.I + z ≠ 0) :
    cayleyDisc (cayleyUHP z) = z := by
  rw [cayleyDisc_def, one_sub_cayleyUHP hz, one_add_cayleyUHP hz]
  have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hz, h2i]

theorem cayleyUHP_cayleyDisc {w : ℂ} (hw : 1 + w ≠ 0) :
    cayleyUHP (cayleyDisc w) = w := by
  rw [cayleyUHP_def, cayleyDisc_def]
  have hden : Complex.I + Complex.I * (1 - w) / (1 + w) = 2 * Complex.I / (1 + w) := by
    field_simp [hw]; ring
  have hnum : Complex.I - Complex.I * (1 - w) / (1 + w) = 2 * Complex.I * w / (1 + w) := by
    field_simp [hw]; ring
  have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [hnum, hden]
  field_simp [hw, h2i]

theorem add_I_cayleyDisc_ne_zero {w : ℂ} (hw : 1 + w ≠ 0) :
    Complex.I + cayleyDisc w ≠ 0 := by
  rw [cayleyDisc_def]
  have heq : Complex.I + Complex.I * (1 - w) / (1 + w) = 2 * Complex.I / (1 + w) := by
    field_simp [hw]; ring
  rw [heq]
  exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hw

theorem cayleyDisc_im_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : 1 + w ≠ 0) :
    0 ≤ (cayleyDisc w).im := by
  rw [← norm_cayleyUHP_le_one_iff (add_I_cayleyDisc_ne_zero hw1), cayleyUHP_cayleyDisc hw1]
  exact hw

theorem cayleyDisc_im_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cayleyDisc w).im := by
  have hw1 : 1 + w ≠ 0 := one_add_ne_zero_of_norm_lt_one hw
  rw [← norm_cayleyUHP_lt_one_iff (add_I_cayleyDisc_ne_zero hw1), cayleyUHP_cayleyDisc hw1]
  exact hw

theorem differentiableOn_cayleyUHP :
    DifferentiableOn ℂ cayleyUHP {z : ℂ | Complex.I + z ≠ 0} :=
  ((differentiable_const Complex.I).sub differentiable_id).differentiableOn.div
    ((differentiable_const Complex.I).add differentiable_id).differentiableOn fun _ hz ↦ hz

theorem differentiableOn_cayleyDisc :
    DifferentiableOn ℂ cayleyDisc {w : ℂ | 1 + w ≠ 0} :=
  (((differentiable_const Complex.I).mul
    ((differentiable_const 1).sub differentiable_id)).differentiableOn).div
    ((differentiable_const 1).add differentiable_id).differentiableOn fun _ hw ↦ hw

theorem differentiableOn_tubeCayley (n : ℕ) :
    DifferentiableOn ℂ (tubeCayley (n := n)) {z : Fin n → ℂ | ∀ i, Complex.I + z i ≠ 0} :=
  differentiableOn_pi.mpr fun i ↦ differentiableOn_cayleyUHP.comp
    (differentiable_apply i).differentiableOn fun _ hz ↦ hz i

theorem differentiableOn_tubeCayleyInv (n : ℕ) :
    DifferentiableOn ℂ (tubeCayleyInv (n := n)) (unitPolydisc n) :=
  differentiableOn_pi.mpr fun i ↦ differentiableOn_cayleyDisc.comp
    (differentiable_apply i).differentiableOn fun _ hw ↦
      one_add_ne_zero_of_norm_lt_one (mem_unitPolydisc_iff.mp hw i)

/-- Exact identification of the real Cayley image with `circleChar (Real.arctan x / π)`. -/
theorem cayleyUHP_ofReal_eq_circleChar (x : ℝ) :
    cayleyUHP (x : ℂ) =
      PolydiscHardyCore.circleChar ((Real.arctan x / Real.pi : ℝ) : AddCircle (1 : ℝ)) := by
  set u : ℝ := Real.arctan x
  have hu_gt : -(Real.pi / 2) < u := Real.neg_pi_div_two_lt_arctan x
  have hu_lt : u < Real.pi / 2 := Real.arctan_lt_pi_div_two x
  have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨hu_gt, hu_lt⟩
  have hcos_c : (Real.cos u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have hx_tan : x = Real.sin u / Real.cos u := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  rw [PolydiscHardyCore.circleChar_coe_real]
  have harg : (2 * (Real.pi : ℂ) * Complex.I * ((u / Real.pi : ℝ) : ℂ)) =
      (u : ℂ) * Complex.I - (-(u : ℂ) * Complex.I) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]; ring
  have hexp_neg : Complex.exp (-(u : ℂ) * Complex.I) =
      (Real.cos u : ℂ) - (Real.sin u : ℂ) * Complex.I := by
    rw [show -(u : ℂ) * Complex.I = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [harg, Complex.exp_sub, Complex.exp_mul_I, hexp_neg]
  rw [cayleyUHP_def, hx_tan]
  have hden : Complex.I + ((Real.sin u / Real.cos u : ℝ) : ℂ) ≠ 0 := by
    simpa [hx_tan] using add_I_ne_zero_of_im_nonneg (by simp : (0 : ℝ) ≤ (x : ℂ).im)
  have hden_exp : ((Real.cos u : ℂ) - (Real.sin u : ℂ) * Complex.I) ≠ 0 := by
    rw [← hexp_neg]; exact Complex.exp_ne_zero _
  rw [div_eq_div_iff hden hden_exp]
  push_cast
  have hcs : Complex.cos (u : ℂ) ^ 2 + Complex.sin (u : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq _
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at *
  field_simp [hcos_c]
  ring_nf
  rw [Complex.I_sq]
  ring_nf

theorem one_add_cayleyUHP_ofReal_norm_sq (x : ℝ) :
    ‖1 + cayleyUHP (x : ℂ)‖ ^ 2 = 4 / (1 + x ^ 2) := by
  have hx : Complex.I + (x : ℂ) ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  rw [one_add_cayleyUHP hx, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    div_pow]
  congr 1
  · norm_num
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_add, add_zero]
    ring

theorem one_add_reg_cayleyUHP_ofReal_norm_ge (x : ℝ) (η : ℝ) :
    4 / (1 + x ^ 2) ≤ ‖1 + cayleyUHP (x : ℂ) + (η : ℂ) * (1 - cayleyUHP (x : ℂ))‖ ^ 2 := by
  have hx : Complex.I + (x : ℂ) ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  rw [one_add_reg_cayleyUHP hx η, norm_div, norm_mul, Complex.norm_ofNat, div_pow]
  have hden : ‖Complex.I + (x : ℂ)‖ ^ 2 = 1 + x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_add, add_zero]
    ring
  have hnum : 1 ≤ ‖Complex.I + (η : ℂ) * (x : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, zero_add, add_zero]
    nlinarith [sq_nonneg (η * x)]
  rw [hden, mul_pow]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end CayleyMaps

/-! ### 2. Boundary Cayley Jacobian and Measure-Preserving Transport -/

section CayleyMeasure

/-- Maps `x : Fin n → ℝ` into `Fin n → AddCircle (1 : ℝ)` via `x i ↦ arctan (x i) / π`. -/
noncomputable def realToTorus {n : ℕ} (x : Fin n → ℝ) : Fin n → AddCircle (1 : ℝ) :=
  fun i ↦ ((Real.arctan (x i) / Real.pi : ℝ) : AddCircle (1 : ℝ))

theorem realToTorus_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    realToTorus x i = ((Real.arctan (x i) / Real.pi : ℝ) : AddCircle (1 : ℝ)) := rfl

theorem circleChar_realToTorus {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    PolydiscHardyCore.circleChar (realToTorus x i) = cayleyUHP (x i : ℂ) :=
  (cayleyUHP_ofReal_eq_circleChar (x i)).symm

/-- Measurable left inverse to `realToTorus` on `Fin n → AddCircle (1 : ℝ)`. -/
noncomputable def torusToReal {n : ℕ} (θ : Fin n → AddCircle (1 : ℝ)) : Fin n → ℝ :=
  fun i ↦ Real.tan (Real.pi * (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (θ i) : ℝ))

/-- Coordinate product Cayley density `∏ i, (π * (1 + x i ^ 2))⁻¹` on `Fin n → ℝ`. -/
noncomputable def cayleyWeightNN {n : ℕ} (x : Fin n → ℝ) : ℝ≥0 :=
  ⟨∏ i : Fin n, (Real.pi * (1 + x i ^ 2))⁻¹,
    Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (by positivity))⟩

/-- Extended-nonnegative Cayley density on `Fin n → ℝ`. -/
noncomputable def cayleyWeight {n : ℕ} (x : Fin n → ℝ) : ℝ≥0∞ :=
  (cayleyWeightNN x : ℝ≥0∞)

theorem cayleyWeightNN_apply {n : ℕ} (x : Fin n → ℝ) :
    (cayleyWeightNN x : ℝ) = ∏ i : Fin n, (Real.pi * (1 + x i ^ 2))⁻¹ := rfl

theorem cayleyWeight_pos {n : ℕ} (x : Fin n → ℝ) : 0 < cayleyWeight x := by
  change (0 : ℝ≥0∞) < ((cayleyWeightNN x : ℝ≥0) : ℝ≥0∞)
  rw [ENNReal.coe_pos, ← NNReal.coe_pos, cayleyWeightNN_apply]
  exact Finset.prod_pos fun _ _ ↦ inv_pos.mpr (mul_pos Real.pi_pos (by positivity))

@[fun_prop]
theorem continuous_realToTorus (n : ℕ) : Continuous (realToTorus (n := n)) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' (p := (1 : ℝ))).comp
    ((Real.continuous_arctan.comp (continuous_apply i)).div_const Real.pi)

@[fun_prop]
theorem measurable_realToTorus (n : ℕ) : Measurable (realToTorus (n := n)) :=
  (continuous_realToTorus n).measurable

@[fun_prop]
theorem continuous_cayleyWeightNN (n : ℕ) : Continuous (cayleyWeightNN (n := n)) := by
  refine Continuous.nonnegMk ?_ _
  change Continuous fun y : Fin n → ℝ ↦ ∏ i ∈ (Finset.univ : Finset (Fin n)),
    (Real.pi * (1 + y i ^ 2))⁻¹
  have hprod : ∀ s : Finset (Fin n),
      Continuous fun y : Fin n → ℝ ↦ ∏ i ∈ s, (Real.pi * (1 + y i ^ 2))⁻¹ := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun y ↦ ?_) ih
      exact (mul_pos Real.pi_pos (by positivity)).ne'
  exact hprod Finset.univ

@[fun_prop]
theorem measurable_cayleyWeightNN (n : ℕ) : Measurable (cayleyWeightNN (n := n)) :=
  (continuous_cayleyWeightNN n).measurable

@[fun_prop]
theorem measurable_cayleyWeight (n : ℕ) : Measurable (cayleyWeight (n := n)) :=
  ENNReal.continuous_coe.measurable.comp (measurable_cayleyWeightNN n)

theorem torusToReal_realToTorus {n : ℕ} (x : Fin n → ℝ) : torusToReal (realToTorus x) = x := by
  ext i
  dsimp only [torusToReal, realToTorus]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmem : Real.arctan (x i) / Real.pi ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
    have h1 := Real.neg_pi_div_two_lt_arctan (x i)
    have h2 := Real.arctan_lt_pi_div_two (x i)
    exact ⟨(lt_div_iff₀ hpi).mpr (by linarith), (div_le_iff₀ hpi).mpr (by linarith)⟩
  have heq : (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ))
      ((Real.arctan (x i) / Real.pi : ℝ) : AddCircle (1 : ℝ)) : ℝ) =
      Real.arctan (x i) / Real.pi :=
    AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) hmem
  rw [heq, mul_div_cancel₀ _ hpi.ne', Real.tan_arctan]

theorem realToTorus_injective (n : ℕ) : Function.Injective (realToTorus (n := n)) :=
  Function.LeftInverse.injective (torusToReal_realToTorus (n := n))

@[fun_prop]
theorem measurable_torusToReal (n : ℕ) : Measurable (torusToReal (n := n)) := by
  have htan_meas : Measurable Real.tan := by
    have heq : Real.tan = fun x ↦ Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [heq]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hme : Measurable (fun θ : AddCircle (1 : ℝ) ↦
      (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) θ : ℝ)) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2 : ℝ))).measurable
  exact htan_meas.comp
    (measurable_const.mul (hme.comp (continuous_apply i).measurable))

theorem range_realToTorus (n : ℕ) :
    Set.range (realToTorus (n := n)) =
      {θ : Fin n → AddCircle (1 : ℝ) | ∀ i, θ i ≠ ((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ))} := by
  ext θ
  constructor
  · rintro ⟨x, rfl⟩ i
    dsimp only [realToTorus]
    have hmem1 : Real.arctan (x i) / Real.pi ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
      have h1 := Real.neg_pi_div_two_lt_arctan (x i)
      have h2 := Real.arctan_lt_pi_div_two (x i)
      exact ⟨(lt_div_iff₀ Real.pi_pos).mpr (by linarith),
        (div_le_iff₀ Real.pi_pos).mpr (by linarith)⟩
    have hmem2 : (1 / 2 : ℝ) ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by norm_num
    have hcoe_eq : ((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      have hdiff : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) -
          ((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [← QuotientAddGroup.mk_sub]; norm_num
      exact (sub_eq_zero.mp hdiff).symm
    rw [hcoe_eq]
    intro hbad
    have hinj := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) (a := -(1 / 2 : ℝ))
      hmem1 hmem2).mp hbad
    have h2 := Real.arctan_lt_pi_div_two (x i)
    have hlt : Real.arctan (x i) / Real.pi < 1 / 2 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
    linarith
  · intro hθ
    refine ⟨torusToReal θ, funext fun i ↦ ?_⟩
    dsimp only [realToTorus, torusToReal]
    have hmem := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (θ i)).property
    have hne : (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (θ i) : ℝ) ≠
        -(1 / 2 : ℝ) + 1 := by
      intro heq
      have hcoe := AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) (y := θ i)
      rw [heq] at hcoe
      have hper : ((-(1 / 2 : ℝ) + 1 : ℝ) : AddCircle (1 : ℝ)) =
          ((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      rw [hper] at hcoe
      exact hθ i hcoe.symm
    have hlt1 : (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (θ i) : ℝ) < 1 / 2 := by
      refine lt_of_le_of_ne (by linarith [hmem.2]) fun hval ↦ ?_
      apply hne; linarith
    have htan : Real.arctan
        (Real.tan (Real.pi * (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (θ i) : ℝ))) =
        Real.pi * (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (θ i) : ℝ) :=
      Real.arctan_tan (by nlinarith [hmem.1, Real.pi_pos]) (by nlinarith [hlt1, Real.pi_pos])
    rw [htan, mul_div_cancel_left₀ _ Real.pi_ne_zero]
    exact AddCircle.coe_equivIoc

theorem measurableEmbedding_realToTorus (n : ℕ) :
    MeasurableEmbedding (realToTorus (n := n)) where
  injective := realToTorus_injective n
  measurable := measurable_realToTorus n
  measurableSet_image' s hs := by
    have hrange : MeasurableSet (Set.range (realToTorus (n := n))) := by
      rw [range_realToTorus]
      have heq : {θ : Fin n → AddCircle (1 : ℝ) |
          ∀ i, θ i ≠ ((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ))} =
          ⋂ i : Fin n, ((fun θ : Fin n → AddCircle (1 : ℝ) ↦ θ i) ⁻¹'
            {((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ))})ᶜ := by
        ext θ; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        ((continuous_apply i).measurable (measurableSet_singleton _)).compl
    have himg : realToTorus '' s = Set.range (realToTorus (n := n)) ∩ torusToReal ⁻¹' s := by
      ext θ
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, by simpa [torusToReal_realToTorus] using hx⟩
      · rintro ⟨⟨x, rfl⟩, hx⟩
        refine ⟨x, ?_, rfl⟩
        simpa [torusToReal_realToTorus] using hx
    rw [himg]
    exact hrange.inter (measurable_torusToReal n hs)

private lemma lintegral_unitCircleMeasure_eq_real (g : AddCircle (1 : ℝ) → ℝ≥0∞) :
    ∫⁻ θ : AddCircle (1 : ℝ), g θ ∂PolydiscHardyCore.unitCircleMeasure =
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.pi * (1 + x ^ 2))⁻¹ *
        g ((Real.arctan x / Real.pi : ℝ) : AddCircle (1 : ℝ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hvol : PolydiscHardyCore.unitCircleMeasure = (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one, one_smul]
  rw [hvol, ← AddCircle.lintegral_preimage (1 : ℝ) (-(1 / 2 : ℝ)) g]
  have hae : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) =ᵐ[volume]
      Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
    have h1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h1]
    exact Ioo_ae_eq_Ioc
  rw [← setLIntegral_congr hae]
  let ψ : ℝ → ℝ := fun x ↦ Real.arctan x / Real.pi
  have himg : ψ '' Set.univ = Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    ext t
    constructor
    · rintro ⟨x, -, rfl⟩
      have h1 := Real.neg_pi_div_two_lt_arctan x
      have h2 := Real.arctan_lt_pi_div_two x
      exact ⟨(lt_div_iff₀ Real.pi_pos).mpr (by linarith),
        (div_lt_iff₀ Real.pi_pos).mpr (by linarith)⟩
    · intro ht
      refine ⟨Real.tan (Real.pi * t), trivial, ?_⟩
      dsimp only [ψ]
      rw [Real.arctan_tan (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos]),
        mul_div_cancel_left₀ _ Real.pi_ne_zero]
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt ψ ((Real.pi * (1 + x ^ 2))⁻¹) Set.univ x := fun x _ ↦ by
    have h1 := (Real.hasDerivAt_arctan x).div_const Real.pi
    have h2 : 1 / (1 + x ^ 2) / Real.pi = (Real.pi * (1 + x ^ 2))⁻¹ := by
      field_simp [Real.pi_ne_zero]
    exact (h1.congr_deriv h2).hasDerivWithinAt
  have hinj : Set.InjOn ψ Set.univ := fun _ _ _ _ h ↦
    Real.arctan_injective ((div_left_inj₀ Real.pi_ne_zero).mp h)
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj,
    Measure.restrict_univ]
  refine lintegral_congr fun x ↦ ?_
  rw [abs_of_pos (inv_pos.mpr (mul_pos Real.pi_pos (by positivity)))]

/-- Exact pushforward identity: `polydiscTorusMeasure n` is the pushforward of Lebesgue measure on
`Fin n → ℝ` weighted by `cayleyWeight` along `realToTorus`. -/
theorem measurePreserving_realToTorus (n : ℕ) :
    MeasurePreserving (realToTorus (n := n))
      ((volume : Measure (Fin n → ℝ)).withDensity (cayleyWeight (n := n)))
      (polydiscTorusMeasure n) := by
  refine ⟨measurable_realToTorus n, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_realToTorus n) hs,
    withDensity_apply _ ((measurable_realToTorus n) hs)]
  have hlin : ∀ (m : ℕ) (g : (Fin m → AddCircle (1 : ℝ)) → ℝ≥0∞), Measurable g →
      ∫⁻ θ, g θ ∂polydiscTorusMeasure m =
        ∫⁻ x : Fin m → ℝ, cayleyWeight x * g (realToTorus x) := by
    intro m
    induction m with
    | zero =>
      intro g _
      have hvol1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp
      have htor1 : polydiscTorusMeasure 0 Set.univ = 1 := by simp
      have hg_tor : (fun θ : Fin 0 → AddCircle (1 : ℝ) ↦ g θ) = fun _ ↦ g 0 :=
        funext fun θ ↦ by rw [Subsingleton.elim θ 0]
      have hg_real : (fun x : Fin 0 → ℝ ↦ cayleyWeight x * g (realToTorus x)) =
          fun _ ↦ g 0 := funext fun x ↦ by
        have hx0 : realToTorus x = (0 : Fin 0 → AddCircle (1 : ℝ)) := Subsingleton.elim _ _
        have hnn0 : cayleyWeightNN x = 1 := by
          ext1; simp [cayleyWeightNN_apply]
        have hw0 : cayleyWeight x = 1 := by simp [cayleyWeight, hnn0]
        rw [hx0, hw0, one_mul]
      rw [hg_tor, hg_real, lintegral_const, lintegral_const, htor1, hvol1]
    | succ m ih =>
      intro g hg
      have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      let eT := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ AddCircle (1 : ℝ)) 0
      let μT : Fin (m + 1) → Measure (AddCircle (1 : ℝ)) :=
        fun _ ↦ @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩
      have hmpT : MeasurePreserving eT.symm
          (PolydiscHardyCore.unitCircleMeasure.prod (polydiscTorusMeasure m))
          (polydiscTorusMeasure (m + 1)) := by
        rw [polydiscTorusMeasure_def, polydiscTorusMeasure_def,
          PolydiscHardyCore.unitCircleMeasure_def]
        exact (measurePreserving_piFinSuccAbove μT 0).symm
      let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hmpR : MeasurePreserving eR.symm
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
          (volume : Measure (Fin (m + 1) → ℝ)) :=
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
      rw [← hmpT.lintegral_comp_emb eT.symm.measurableEmbedding g,
        ← hmpR.lintegral_comp_emb eR.symm.measurableEmbedding]
      have hgT : Measurable (fun p : AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ)) ↦
          g (eT.symm p)) := hg.comp eT.symm.measurable
      have hgR : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
          cayleyWeight (eR.symm p) * g (realToTorus (eR.symm p))) :=
        ((measurable_cayleyWeight (m + 1)).comp eR.symm.measurable).mul
          (hg.comp ((measurable_realToTorus (m + 1)).comp eR.symm.measurable))
      rw [lintegral_prod _ hgT.aemeasurable, lintegral_prod _ hgR.aemeasurable]
      have heT_cons : ∀ (θ₀ : AddCircle (1 : ℝ)) (θ' : Fin m → AddCircle (1 : ℝ)),
          eT.symm (θ₀, θ') = Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ' := fun θ₀ θ' ↦ by
        ext i; simp [eT, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      have heR_cons : ∀ (x₀ : ℝ) (x' : Fin m → ℝ),
          eR.symm (x₀, x') = Fin.cons (α := fun _ ↦ ℝ) x₀ x' := fun x₀ x' ↦ by
        ext i; simp [eR, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      have hrt_cons : ∀ (x₀ : ℝ) (x' : Fin m → ℝ),
          realToTorus (Fin.cons x₀ x') =
            Fin.cons ((Real.arctan x₀ / Real.pi : ℝ) : AddCircle (1 : ℝ)) (realToTorus x') :=
        fun x₀ x' ↦ by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [realToTorus]
          · simp [realToTorus]
      have hw_cons : ∀ (x₀ : ℝ) (x' : Fin m → ℝ),
          cayleyWeight (Fin.cons x₀ x') =
            ENNReal.ofReal (Real.pi * (1 + x₀ ^ 2))⁻¹ * cayleyWeight x' := fun x₀ x' ↦ by
        simp only [cayleyWeight]
        let c₀ : ℝ≥0 := ⟨(Real.pi * (1 + x₀ ^ 2))⁻¹,
          inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (by positivity))⟩
        have hnn : cayleyWeightNN (Fin.cons x₀ x') = c₀ * cayleyWeightNN x' := by
          apply NNReal.eq
          rw [cayleyWeightNN_apply, Fin.prod_univ_succ, NNReal.coe_mul, cayleyWeightNN_apply]
          rfl
        rw [hnn, ENNReal.coe_mul]
        congr 1
        have hc₀ : (0 : ℝ) ≤ (Real.pi * (1 + x₀ ^ 2))⁻¹ :=
          inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (by positivity))
        rw [ENNReal.ofReal_eq_coe_nnreal hc₀]
        rfl
      have hstep : ∀ θ₀ : AddCircle (1 : ℝ),
          (∫⁻ θ' : Fin m → AddCircle (1 : ℝ), g (eT.symm (θ₀, θ')) ∂polydiscTorusMeasure m) =
            ∫⁻ x' : Fin m → ℝ, cayleyWeight x' * g (Fin.cons θ₀ (realToTorus x')) := by
        intro θ₀
        have heq : (fun θ' ↦ g (eT.symm (θ₀, θ'))) =
            fun θ' ↦ g (Fin.cons θ₀ θ') := funext fun θ' ↦ by rw [heT_cons]
        rw [heq]
        exact ih (fun θ' ↦ g (Fin.cons θ₀ θ'))
          (hg.comp (measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_const
            (fun j ↦ measurable_pi_apply j) i))
      simp_rw [hstep]
      rw [lintegral_unitCircleMeasure_eq_real]
      refine lintegral_congr fun x₀ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x' ↦ ?_
      rw [heR_cons, hrt_cons, hw_cons]
      ring
  have hind_m : Measurable (s.indicator (fun _ : Fin n → AddCircle (1 : ℝ) ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hs
  have h1 := hlin n (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) hind_m
  rw [lintegral_indicator hs, setLIntegral_one] at h1
  rw [h1, ← lintegral_indicator (measurable_realToTorus n hs)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : realToTorus x ∈ s
  · simp [hx, mul_one]
  · simp [hx, mul_zero]

theorem ae_polydiscTorusMeasure_iff_ae_real {n : ℕ} {P : (Fin n → AddCircle (1 : ℝ)) → Prop}
    (hP : MeasurableSet {θ | P θ}) :
    (∀ᵐ θ ∂polydiscTorusMeasure n, P θ) ↔ ∀ᵐ x : Fin n → ℝ, P (realToTorus x) := by
  have hmp := measurePreserving_realToTorus n
  rw [← hmp.map_eq, ae_map_iff (measurable_realToTorus n).aemeasurable hP,
    ae_withDensity_iff (measurable_cayleyWeight n)]
  refine ⟨fun h ↦ h.mono fun x hx ↦ hx (cayleyWeight_pos x).ne',
    fun h ↦ h.mono fun x hx _ ↦ hx⟩

theorem ae_polydiscTorusMeasure_imp_ae_real {n : ℕ} {P : (Fin n → AddCircle (1 : ℝ)) → Prop}
    (h : ∀ᵐ θ ∂polydiscTorusMeasure n, P θ) :
    ∀ᵐ x : Fin n → ℝ, P (realToTorus x) := by
  have h1 := (measurePreserving_realToTorus n).quasiMeasurePreserving.ae h
  rw [ae_withDensity_iff (measurable_cayleyWeight n)] at h1
  exact h1.mono fun x hx ↦ hx (cayleyWeight_pos x).ne'

theorem ae_circleChar_ne_neg_one (n : ℕ) :
    ∀ᵐ θ : Fin n → AddCircle (1 : ℝ) ∂polydiscTorusMeasure n,
      ∀ i : Fin n, PolydiscHardyCore.circleChar (θ i) ≠ -1 := by
  have hmeas : MeasurableSet {θ : Fin n → AddCircle (1 : ℝ) |
      ∀ i : Fin n, θ i ≠ ((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ))} := by
    have heq : {θ : Fin n → AddCircle (1 : ℝ) |
        ∀ i : Fin n, θ i ≠ ((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ))} =
        ⋂ i : Fin n, ((fun θ : Fin n → AddCircle (1 : ℝ) ↦ θ i) ⁻¹'
          {((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ))})ᶜ := by
      ext θ; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ ((measurable_pi_apply i) (measurableSet_singleton _)).compl
  have hae : ∀ᵐ θ : Fin n → AddCircle (1 : ℝ) ∂polydiscTorusMeasure n,
      ∀ i : Fin n, θ i ≠ ((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [ae_polydiscTorusMeasure_iff_ae_real hmeas]
    refine Eventually.of_forall fun x ↦ ?_
    change realToTorus x ∈ {θ | ∀ i, θ i ≠ _}
    rw [← range_realToTorus]
    exact ⟨x, rfl⟩
  filter_upwards [hae] with θ hθ i
  have hex : θ ∈ Set.range (realToTorus (n := n)) := by rw [range_realToTorus]; exact hθ
  obtain ⟨x, hx⟩ := hex
  rw [← hx, realToTorus, ← cayleyUHP_ofReal_eq_circleChar]
  intro hneg1
  have hden : Complex.I + (x i : ℂ) ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  rw [cayleyUHP_def, div_eq_iff hden] at hneg1
  have him := congrArg Complex.im hneg1
  simp at him
  linarith

theorem lintegral_polydiscTorusMeasure_eq {n : ℕ} (g : (Fin n → AddCircle (1 : ℝ)) → ℝ≥0∞) :
    ∫⁻ θ, g θ ∂polydiscTorusMeasure n =
      ∫⁻ x : Fin n → ℝ, cayleyWeight x * g (realToTorus x) := by
  rw [← (measurePreserving_realToTorus n).lintegral_comp_emb
    (measurableEmbedding_realToTorus n) g]
  by_cases hg : AEMeasurable (g ∘ realToTorus) (volume.withDensity (cayleyWeight (n := n)))
  · exact lintegral_withDensity_eq_lintegral_mul₀' (measurable_cayleyWeight n).aemeasurable hg
  · exact lintegral_withDensity_eq_lintegral_mul_non_measurable
      (volume : Measure (Fin n → ℝ)) (measurable_cayleyWeight n)
      (Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top) (fun x ↦ g (realToTorus x))

theorem integrable_polydiscTorusMeasure_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : (Fin n → AddCircle (1 : ℝ)) → E} :
    Integrable g (polydiscTorusMeasure n) ↔
      Integrable (fun x : Fin n → ℝ ↦ (cayleyWeightNN x : ℝ) • g (realToTorus x)) := by
  have h1 := (measurePreserving_realToTorus n).integrable_comp_emb
    (measurableEmbedding_realToTorus n) (g := g)
  rw [← h1]
  exact integrable_withDensity_iff_integrable_smul (measurable_cayleyWeightNN n)

theorem integral_polydiscTorusMeasure_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : (Fin n → AddCircle (1 : ℝ)) → E} :
    ∫ θ, g θ ∂polydiscTorusMeasure n =
      ∫ x : Fin n → ℝ, (cayleyWeightNN x : ℝ) • g (realToTorus x) := by
  rw [← (measurePreserving_realToTorus n).integral_comp (measurableEmbedding_realToTorus n) g]
  exact integral_withDensity_eq_integral_smul (measurable_cayleyWeightNN n) (g ∘ realToTorus)

end CayleyMeasure

end Complex
