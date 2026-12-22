/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Basic.Sign.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# One-Dimensional Helmholtz Resolvent Kernel `(1 - ∂ₓ²)⁻¹` on `ℝ`

This file develops the one-dimensional screened Helmholtz Green's kernel
`G(x) = (1 / 2) * exp (-|x|)` and its spatial derivative kernel
`G'(x) = -(1 / 2) * (SignType.sign x : ℝ) * exp (-|x|)`, together with the convolution operators
`helmholtzConv1D` and `helmholtzDerivConv1D`, Young's `L¹ → L^p` (`1 ≤ p ≤ ∞`) and `L^p → L^p`
estimates, classical everywhere-differentiability `d/dx (G * f) = G' * f` for `f ∈ L^p(ℝ)`, bounded
`L^p` linear operators `helmholtzConv1DL` and `helmholtzDerivConv1DL`, and exponential exterior
tail bounds on half-lines `(b, ∞)` and `(-∞, b)`.

## Main declarations

* `RealLineHelmholtz.helmholtzKernel1D`, `RealLineHelmholtz.helmholtzDerivKernel1D`
* `RealLineHelmholtz.integrable_helmholtzKernel1D`,
  `RealLineHelmholtz.integral_helmholtzKernel1D`,
  `RealLineHelmholtz.eLpNorm_helmholtzKernel1D_le_one`,
  `RealLineHelmholtz.eLpNorm_helmholtzDerivKernel1D_le_one`
* `RealLineHelmholtz.helmholtzConv1D`, `RealLineHelmholtz.helmholtzDerivConv1D`
* `RealLineHelmholtz.helmholtzConv1D_nonneg`, `RealLineHelmholtz.helmholtzConv1D_mono`,
  `RealLineHelmholtz.abs_helmholtzDerivConv1D_le`
* `RealLineHelmholtz.eLpNorm_helmholtzConv1D_le`,
  `RealLineHelmholtz.eLpNorm_helmholtzDerivConv1D_le`,
  `RealLineHelmholtz.eLpNorm_helmholtzConv1D_le_of_integrable`,
  `RealLineHelmholtz.eLpNorm_helmholtzDerivConv1D_le_of_integrable`
* `RealLineHelmholtz.hasDerivAt_helmholtzConv1D_of_memLp`,
  `RealLineHelmholtz.continuous_helmholtzConv1D_of_memLp`,
  `RealLineHelmholtz.continuous_helmholtzDerivConv1D_of_memLp`
* `RealLineHelmholtz.helmholtzConv1DL`, `RealLineHelmholtz.helmholtzDerivConv1DL`
* `RealLineHelmholtz.eLpNorm_restrict_Ioi_helmholtzConv1D_le`,
  `RealLineHelmholtz.eLpNorm_restrict_Ioi_helmholtzDerivConv1D_le`,
  `RealLineHelmholtz.eLpNorm_restrict_Iio_helmholtzConv1D_le`,
  `RealLineHelmholtz.eLpNorm_restrict_Iio_helmholtzDerivConv1D_le`

## References

* Christian Hong, *On local energy decay for solutions to the b-family of peakon equations*,
  arXiv:2408.07043 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti Topology
open scoped Convolution ENNReal NNReal

namespace RealLineHelmholtz

/-! ### Kernels `G(x) = (1 / 2) exp (-|x|)` and `G'(x) = -(1 / 2) sign(x) exp (-|x|)` -/

/-- The one-dimensional modified Helmholtz Green's kernel `G(x) = (1 / 2) * exp (-|x|)`. -/
def helmholtzKernel1D (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.exp (-|x|)

/-- Definitional formula for `RealLineHelmholtz.helmholtzKernel1D`. -/
theorem helmholtzKernel1D_def (x : ℝ) :
    helmholtzKernel1D x = (1 / 2 : ℝ) * Real.exp (-|x|) := by
  unfold helmholtzKernel1D; rfl

/-- The weak spatial derivative of `helmholtzKernel1D`:
`G'(x) = -(1 / 2) * (SignType.sign x : ℝ) * exp (-|x|)`. -/
def helmholtzDerivKernel1D (x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (SignType.sign x : ℝ) * Real.exp (-|x|)

/-- Definitional formula for `RealLineHelmholtz.helmholtzDerivKernel1D`. -/
theorem helmholtzDerivKernel1D_def (x : ℝ) :
    helmholtzDerivKernel1D x = -(1 / 2 : ℝ) * (SignType.sign x : ℝ) * Real.exp (-|x|) := by
  unfold helmholtzDerivKernel1D; rfl

@[simp, grind =] theorem helmholtzKernel1D_neg (x : ℝ) :
    helmholtzKernel1D (-x) = helmholtzKernel1D x := by
  simp [helmholtzKernel1D_def]

@[simp, grind =] theorem helmholtzDerivKernel1D_neg (x : ℝ) :
    helmholtzDerivKernel1D (-x) = -helmholtzDerivKernel1D x := by
  simp [helmholtzDerivKernel1D_def, Left.sign_neg]

theorem helmholtzKernel1D_pos (x : ℝ) : 0 < helmholtzKernel1D x := by
  rw [helmholtzKernel1D_def]; positivity

theorem helmholtzKernel1D_nonneg (x : ℝ) : 0 ≤ helmholtzKernel1D x :=
  (helmholtzKernel1D_pos x).le

theorem helmholtzKernel1D_le_half (x : ℝ) : helmholtzKernel1D x ≤ 1 / 2 := by
  rw [helmholtzKernel1D_def]
  exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by simp))

private lemma abs_coe_sign_le_one (x : ℝ) : |(SignType.sign x : ℝ)| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

theorem abs_helmholtzDerivKernel1D_le (x : ℝ) :
    |helmholtzDerivKernel1D x| ≤ helmholtzKernel1D x := by
  rw [helmholtzDerivKernel1D_def, helmholtzKernel1D_def, abs_mul, abs_mul,
    abs_of_nonneg (Real.exp_pos _).le]
  have hs := abs_coe_sign_le_one x
  have hhalf : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hhalf]
  nlinarith [Real.exp_pos (-|x|)]

theorem continuous_helmholtzKernel1D : Continuous helmholtzKernel1D := by
  unfold helmholtzKernel1D; fun_prop

theorem measurable_helmholtzKernel1D : Measurable helmholtzKernel1D :=
  continuous_helmholtzKernel1D.measurable

private lemma measurable_coe_sign : Measurable (fun x : ℝ ↦ (SignType.sign x : ℝ)) := by
  have heq : (fun x : ℝ ↦ (SignType.sign x : ℝ)) =
      fun x ↦ if (0 : ℝ) < x then (1 : ℝ) else if x < 0 then -1 else 0 := by
    ext x
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp
    · simp [h]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

theorem measurable_helmholtzDerivKernel1D : Measurable helmholtzDerivKernel1D := by
  unfold helmholtzDerivKernel1D
  exact ((measurable_const.mul measurable_coe_sign).mul
    (Real.continuous_exp.measurable.comp continuous_abs.measurable.neg))

theorem integrable_helmholtzKernel1D : Integrable helmholtzKernel1D (volume : Measure ℝ) := by
  have heq : helmholtzKernel1D = fun x ↦ (1 / 2 : ℝ) * Real.exp (-(1 * |x|)) := by
    ext x; simp [helmholtzKernel1D_def]
  rw [heq]
  exact (TauCeti.integrable_exp_neg_mul_abs one_pos).const_mul (1 / 2 : ℝ)

theorem integral_helmholtzKernel1D : ∫ x : ℝ, helmholtzKernel1D x = 1 := by
  rw [show helmholtzKernel1D = fun x ↦ (1 / 2 : ℝ) * Real.exp (-(1 * |x|)) by
    ext x; simp [helmholtzKernel1D_def], integral_const_mul,
    TauCeti.integral_exp_neg_mul_abs one_pos]
  norm_num

theorem integrable_helmholtzDerivKernel1D :
    Integrable helmholtzDerivKernel1D (volume : Measure ℝ) :=
  integrable_helmholtzKernel1D.mono' measurable_helmholtzDerivKernel1D.aestronglyMeasurable
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using abs_helmholtzDerivKernel1D_le x)

private theorem eLpNorm_helmholtzKernel1D_of_finite {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm helmholtzKernel1D p (volume : Measure ℝ) ≤ 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
    measurable_helmholtzKernel1D.aestronglyMeasurable]
  have hint_eq : ∫⁻ x : ℝ, ‖helmholtzKernel1D x‖ₑ ^ p.toReal =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ p.toReal * (2 / p.toReal)) := by
    have hcongr : (fun x : ℝ ↦ ‖helmholtzKernel1D x‖ₑ ^ p.toReal) =
        fun x : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ p.toReal * Real.exp (-(p.toReal * |x|))) := by
      ext x
      rw [Real.eNorm_of_nonneg (helmholtzKernel1D_nonneg x),
        ENNReal.ofReal_rpow_of_nonneg (helmholtzKernel1D_nonneg x) hr0.le, helmholtzKernel1D_def,
        Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
      ring_nf
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      ((TauCeti.integrable_exp_neg_mul_abs hr0).const_mul _)
      (.of_forall fun _ ↦ by positivity), integral_const_mul,
      TauCeti.integral_exp_neg_mul_abs hr0]
  have hle1 : (1 / 2 : ℝ) ^ p.toReal * (2 / p.toReal) ≤ 1 := by
    have hpow : (1 / 2 : ℝ) ^ p.toReal ≤ 1 / 2 :=
      Real.rpow_le_self_of_le_one (by norm_num) (by norm_num) hr
    have hdiv : (2 / p.toReal) ≤ 2 := by
      rw [div_le_iff₀ hr0]; nlinarith
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) p.toReal]
  rw [hint_eq]
  calc (ENNReal.ofReal ((1 / 2 : ℝ) ^ p.toReal * (2 / p.toReal))) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal 1) ^ (1 / p.toReal) := by gcongr
    _ = 1 := by simp

theorem eLpNorm_helmholtzKernel1D_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm helmholtzKernel1D p (volume : Measure ℝ) ≤ 1 := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top measurable_helmholtzKernel1D.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
    rw [Real.eNorm_of_nonneg (helmholtzKernel1D_nonneg x)]
    exact ENNReal.ofReal_le_one.mpr ((helmholtzKernel1D_le_half x).trans (by norm_num))
  · exact eLpNorm_helmholtzKernel1D_of_finite hp hp_top

theorem memLp_helmholtzKernel1D {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp helmholtzKernel1D p (volume : Measure ℝ) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr
    ((eLpNorm_helmholtzKernel1D_le_one hp).trans_lt ENNReal.one_lt_top)

theorem eLpNorm_helmholtzDerivKernel1D_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm helmholtzDerivKernel1D p (volume : Measure ℝ) ≤ 1 :=
  (eLpNorm_mono_real measurable_helmholtzDerivKernel1D.aestronglyMeasurable fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_helmholtzDerivKernel1D_le x).trans
    (eLpNorm_helmholtzKernel1D_le_one hp)

theorem memLp_helmholtzDerivKernel1D {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp helmholtzDerivKernel1D p (volume : Measure ℝ) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr
    ((eLpNorm_helmholtzDerivKernel1D_le_one hp).trans_lt ENNReal.one_lt_top)

/-! ### Convolution operators `helmholtzConv1D` and `helmholtzDerivConv1D` -/

/-- The one-dimensional Helmholtz inverse `(1 - ∂ₓ²)⁻¹ f = (1 / 2) exp (-|·|) * f`. -/
def helmholtzConv1D (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, helmholtzKernel1D (x - y) * f y

/-- Definitional formula for `RealLineHelmholtz.helmholtzConv1D`. -/
theorem helmholtzConv1D_def (f : ℝ → ℝ) (x : ℝ) :
    helmholtzConv1D f x = ∫ y : ℝ, helmholtzKernel1D (x - y) * f y := by
  unfold helmholtzConv1D; rfl

/-- The derivative convolution `G' * f = ∂ₓ (G * f)`. -/
def helmholtzDerivConv1D (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, helmholtzDerivKernel1D (x - y) * f y

/-- Definitional formula for `RealLineHelmholtz.helmholtzDerivConv1D`. -/
theorem helmholtzDerivConv1D_def (f : ℝ → ℝ) (x : ℝ) :
    helmholtzDerivConv1D f x = ∫ y : ℝ, helmholtzDerivKernel1D (x - y) * f y := by
  unfold helmholtzDerivConv1D; rfl

theorem helmholtzConv1D_eq_convolution (f : ℝ → ℝ) :
    helmholtzConv1D f = helmholtzKernel1D ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f := by
  ext x
  rw [helmholtzConv1D_def, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [← integral_sub_left_eq_self (fun y ↦ helmholtzKernel1D y * f (x - y)) volume x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [sub_sub_cancel]

theorem helmholtzConv1D_eq_convolution_symm (f : ℝ → ℝ) :
    helmholtzConv1D f = f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] helmholtzKernel1D := by
  ext x
  rw [helmholtzConv1D_def, convolution_def]
  simp only [ContinuousLinearMap.mul_apply', mul_comm (f _)]

theorem helmholtzDerivConv1D_eq_convolution (f : ℝ → ℝ) :
    helmholtzDerivConv1D f = helmholtzDerivKernel1D ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f := by
  ext x
  rw [helmholtzDerivConv1D_def, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [← integral_sub_left_eq_self (fun y ↦ helmholtzDerivKernel1D y * f (x - y)) volume x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [sub_sub_cancel]

theorem helmholtzDerivConv1D_eq_convolution_symm (f : ℝ → ℝ) :
    helmholtzDerivConv1D f = f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] helmholtzDerivKernel1D := by
  ext x
  rw [helmholtzDerivConv1D_def, convolution_def]
  simp only [ContinuousLinearMap.mul_apply', mul_comm (f _)]

theorem helmholtzConv1D_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (x : ℝ) :
    helmholtzConv1D f x = helmholtzConv1D g x := by
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

theorem helmholtzDerivConv1D_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (x : ℝ) :
    helmholtzDerivConv1D f x = helmholtzDerivConv1D g x := by
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

theorem helmholtzConv1D_nonneg {f : ℝ → ℝ} (hf : 0 ≤ᵐ[volume] f) (x : ℝ) :
    0 ≤ helmholtzConv1D f x := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf] with y hy
  exact mul_nonneg (helmholtzKernel1D_nonneg _) hy

private lemma integrable_kernel_mul_of_integrable {K f : ℝ → ℝ}
    (hK : AEStronglyMeasurable K volume) (hKb : ∀ y, |K y| ≤ 1 / 2)
    (hf : Integrable f volume) (x : ℝ) : Integrable (fun y ↦ K (x - y) * f y) volume := by
  have hq := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hKm : AEStronglyMeasurable (fun y ↦ K (x - y)) volume := hK.comp_quasiMeasurePreserving hq
  exact hf.bdd_mul hKm (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hKb (x - y))

private lemma integrable_kernel_mul_of_memLp {K f : ℝ → ℝ} {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hK : MemLp K p volume) (hf : MemLp f q volume) (x : ℝ) :
    Integrable (fun y ↦ K (x - y) * f y) volume := by
  have hKx : MemLp (fun y ↦ K (x - y)) p volume :=
    hK.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have : ENNReal.HolderTriple p q 1 := hpq
  exact hKx.integrable_mul hf

theorem integrable_helmholtzKernel1D_mul_of_integrable {f : ℝ → ℝ} (hf : Integrable f volume)
    (x : ℝ) : Integrable (fun y ↦ helmholtzKernel1D (x - y) * f y) volume :=
  integrable_kernel_mul_of_integrable measurable_helmholtzKernel1D.aestronglyMeasurable
    (fun y ↦ by
      rw [abs_of_nonneg (helmholtzKernel1D_nonneg y)]
      exact helmholtzKernel1D_le_half y)
    hf x

theorem integrable_helmholtzDerivKernel1D_mul_of_integrable {f : ℝ → ℝ}
    (hf : Integrable f volume) (x : ℝ) :
    Integrable (fun y ↦ helmholtzDerivKernel1D (x - y) * f y) volume :=
  integrable_kernel_mul_of_integrable measurable_helmholtzDerivKernel1D.aestronglyMeasurable
    (fun y ↦ (abs_helmholtzDerivKernel1D_le y).trans (helmholtzKernel1D_le_half y)) hf x

theorem integrable_helmholtzKernel1D_mul_of_memLp {f : ℝ → ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hf : MemLp f q volume) (x : ℝ) :
    Integrable (fun y ↦ helmholtzKernel1D (x - y) * f y) volume := by
  have hp : q.conjExponent.HolderConjugate q :=
    (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ q)).symm
  exact integrable_kernel_mul_of_memLp hp (memLp_helmholtzKernel1D hp.one_le) hf x

theorem integrable_helmholtzDerivKernel1D_mul_of_memLp {f : ℝ → ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hf : MemLp f q volume) (x : ℝ) :
    Integrable (fun y ↦ helmholtzDerivKernel1D (x - y) * f y) volume := by
  have hp : q.conjExponent.HolderConjugate q :=
    (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ q)).symm
  exact integrable_kernel_mul_of_memLp hp (memLp_helmholtzDerivKernel1D hp.one_le) hf x

theorem helmholtzConv1D_mono {f g : ℝ → ℝ} (hfg : f ≤ᵐ[volume] g) (x : ℝ)
    (hf : Integrable (fun y ↦ helmholtzKernel1D (x - y) * f y))
    (hg : Integrable (fun y ↦ helmholtzKernel1D (x - y) * g y)) :
    helmholtzConv1D f x ≤ helmholtzConv1D g x := by
  refine integral_mono_ae hf hg ?_
  filter_upwards [hfg] with y hy
  exact mul_le_mul_of_nonneg_left hy (helmholtzKernel1D_nonneg _)

theorem abs_helmholtzDerivConv1D_le {f : ℝ → ℝ} (x : ℝ)
    (hf : Integrable (fun y ↦ helmholtzKernel1D (x - y) * |f y|)) :
    |helmholtzDerivConv1D f x| ≤ helmholtzConv1D (fun y ↦ |f y|) x := by
  rw [helmholtzDerivConv1D_def, helmholtzConv1D_def]
  calc |∫ y : ℝ, helmholtzDerivKernel1D (x - y) * f y|
      ≤ ∫ y : ℝ, |helmholtzDerivKernel1D (x - y) * f y| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y : ℝ ↦ helmholtzDerivKernel1D (x - y) * f y)
    _ ≤ ∫ y : ℝ, helmholtzKernel1D (x - y) * |f y| := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hf
          (.of_forall fun y ↦ ?_)
        dsimp only
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_helmholtzDerivKernel1D_le _) (abs_nonneg _)

theorem helmholtzConv1D_le_half_integral_abs {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    |helmholtzConv1D f x| ≤ (1 / 2 : ℝ) * ∫ y : ℝ, |f y| := by
  rw [helmholtzConv1D_def]
  calc |∫ y : ℝ, helmholtzKernel1D (x - y) * f y|
      ≤ ∫ y : ℝ, |helmholtzKernel1D (x - y) * f y| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y : ℝ ↦ helmholtzKernel1D (x - y) * f y)
    _ ≤ ∫ y : ℝ, (1 / 2 : ℝ) * |f y| := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (hf.abs.const_mul _)
          (.of_forall fun y ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (helmholtzKernel1D_nonneg _)]
        exact mul_le_mul_of_nonneg_right (helmholtzKernel1D_le_half _) (abs_nonneg _)
    _ = (1 / 2 : ℝ) * ∫ y : ℝ, |f y| := integral_const_mul _ _

/-! ### Young's `L¹ → L^p` (`1 ≤ p ≤ ∞`) and `L^p → L^p` bounds -/

private lemma opNorm_mul_real_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by simp

private lemma enorm_mul_real_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
  rw [eNorm_eq_nnNorm]
  exact ENNReal.coe_le_one_iff.mpr (by exact_mod_cast opNorm_mul_real_le_one)

private lemma eLpNorm_conv_le_of_integrable_aux {K f : ℝ → ℝ}
    (hKm : AEStronglyMeasurable K volume) (hKb : ∀ {p : ℝ≥0∞}, 1 ≤ p → eLpNorm K p volume ≤ 1)
    (hf : AEStronglyMeasurable f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) p (volume : Measure ℝ) ≤
      eLpNorm f 1 (volume : Measure ℝ) :=
  calc eLpNorm (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) p volume
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm f 1 volume * eLpNorm K p volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ) hf hKm hp
    _ ≤ 1 * eLpNorm f 1 volume * 1 := by
        gcongr
        · exact enorm_mul_real_le_one
        · exact hKb hp
    _ = eLpNorm f 1 volume := by simp

theorem eLpNorm_helmholtzConv1D_le_of_integrable {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (helmholtzConv1D f) p (volume : Measure ℝ) ≤ eLpNorm f 1 (volume : Measure ℝ) := by
  rw [helmholtzConv1D_eq_convolution_symm]
  exact eLpNorm_conv_le_of_integrable_aux measurable_helmholtzKernel1D.aestronglyMeasurable
    (fun h ↦ eLpNorm_helmholtzKernel1D_le_one h) hf hp

theorem eLpNorm_helmholtzDerivConv1D_le_of_integrable {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (helmholtzDerivConv1D f) p (volume : Measure ℝ) ≤ eLpNorm f 1 (volume : Measure ℝ) := by
  rw [helmholtzDerivConv1D_eq_convolution_symm]
  exact eLpNorm_conv_le_of_integrable_aux measurable_helmholtzDerivKernel1D.aestronglyMeasurable
    (fun h ↦ eLpNorm_helmholtzDerivKernel1D_le_one h) hf hp

theorem memLp_helmholtzConv1D_of_integrable {f : ℝ → ℝ} (hf : Integrable f volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp (helmholtzConv1D f) p volume :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr
    ((eLpNorm_helmholtzConv1D_le_of_integrable hf.aestronglyMeasurable hp).trans_lt
      (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top)

theorem memLp_helmholtzDerivConv1D_of_integrable {f : ℝ → ℝ} (hf : Integrable f volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp (helmholtzDerivConv1D f) p volume :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr
    ((eLpNorm_helmholtzDerivConv1D_le_of_integrable hf.aestronglyMeasurable hp).trans_lt
      (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top)

theorem eLpNorm_helmholtzConv1D_le {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (helmholtzConv1D f) p (volume : Measure ℝ) ≤ eLpNorm f p (volume : Measure ℝ) := by
  rw [helmholtzConv1D_eq_convolution]
  calc eLpNorm (helmholtzKernel1D ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) p volume
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm helmholtzKernel1D 1 volume *
          eLpNorm f p volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
          measurable_helmholtzKernel1D.aestronglyMeasurable hf hp
    _ ≤ 1 * 1 * eLpNorm f p volume := by
        gcongr
        · exact enorm_mul_real_le_one
        · exact eLpNorm_helmholtzKernel1D_le_one le_rfl
    _ = eLpNorm f p volume := by simp

theorem eLpNorm_helmholtzDerivConv1D_le {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (helmholtzDerivConv1D f) p (volume : Measure ℝ) ≤ eLpNorm f p (volume : Measure ℝ) := by
  rw [helmholtzDerivConv1D_eq_convolution]
  calc eLpNorm (helmholtzDerivKernel1D ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) p volume
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm helmholtzDerivKernel1D 1 volume *
          eLpNorm f p volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
          measurable_helmholtzDerivKernel1D.aestronglyMeasurable hf hp
    _ ≤ 1 * 1 * eLpNorm f p volume := by
        gcongr
        · exact enorm_mul_real_le_one
        · exact eLpNorm_helmholtzDerivKernel1D_le_one le_rfl
    _ = eLpNorm f p volume := by simp

theorem memLp_helmholtzConv1D {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume) :
    MemLp (helmholtzConv1D f) p volume :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr
    ((eLpNorm_helmholtzConv1D_le hf.aestronglyMeasurable hp).trans_lt hf.eLpNorm_lt_top)

theorem memLp_helmholtzDerivConv1D {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p volume) : MemLp (helmholtzDerivConv1D f) p volume :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr
    ((eLpNorm_helmholtzDerivConv1D_le hf.aestronglyMeasurable hp).trans_lt hf.eLpNorm_lt_top)

/-! ### Classical everywhere differentiability and continuity -/

/-- Everywhere classical differentiability `d/dx (G * f)(x) = (G' * f)(x)` for any `f` in
`L^p(ℝ)` (`1 ≤ p ≤ ∞`). -/
theorem hasDerivAt_helmholtzConv1D_of_memLp {f : ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hf : MemLp f p (volume : Measure ℝ)) (x : ℝ) :
    HasDerivAt (helmholtzConv1D f) (helmholtzDerivConv1D f x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hf_int_sub (x₀ : ℝ) : Integrable (fun y ↦ helmholtzKernel1D (x₀ - y) * f y) volume :=
    integrable_helmholtzKernel1D_mul_of_memLp hf x₀
  have h_env : Integrable (fun y ↦ Real.exp 1 * helmholtzKernel1D (x - y) * |f y|) volume := by
    simpa only [mul_assoc] using ((hf_int_sub x).abs.congr (.of_forall fun y ↦ by
      simp [abs_mul, abs_of_nonneg (helmholtzKernel1D_nonneg _)])).const_mul (Real.exp 1)
  have h_slope_bound : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ y : ℝ, y ≠ x →
      |h⁻¹ * (helmholtzKernel1D (x + h - y) - helmholtzKernel1D (x - y))| ≤
        Real.exp 1 * helmholtzKernel1D (x - y) := by
    filter_upwards [Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 one_pos))
      self_mem_nhdsWithin] with h ⟨hh, hh_ne⟩ y _
    have hh_abs : |h| < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hh
    have hh_abs_ne : |h| ≠ 0 := abs_ne_zero.mpr hh_ne
    have hlip (a b : ℝ) : |Real.exp (-|a|) - Real.exp (-|b|)| ≤
        Real.exp (max (-|a|) (-|b|)) * |a - b| := by
      refine le_trans ?_
        (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (Real.exp_pos _).le)
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (C := Real.exp (max (-|a|) (-|b|)))
        (fun t _ ↦ (Real.hasDerivAt_exp t).differentiableAt)
        (fun t ht ↦ by
          rw [Real.norm_eq_abs, Real.deriv_exp, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          rcases mem_Icc.mp ht with ⟨_, ht2⟩
          exact ht2)
        (convex_Icc (min (-|a|) (-|b|)) (max (-|a|) (-|b|)))
        (mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
        (mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
      simpa only [Real.norm_eq_abs, neg_sub_neg, abs_sub_comm (-|a|), abs_sub_comm |a|] using hm
    have hmax : max (-|x + h - y|) (-|x - y|) ≤ -|x - y| + |h| := by
      refine max_le ?_ (by linarith [abs_nonneg h])
      have h1 : x - y = (x + h - y) + (-h) := by ring
      have htri : |x - y| ≤ |x + h - y| + |h| := by
        rw [h1]
        simpa [abs_neg] using abs_add_le (x + h - y) (-h)
      linarith
    rw [abs_mul, abs_inv, helmholtzKernel1D_def, helmholtzKernel1D_def, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc |h|⁻¹ * ((1 / 2 : ℝ) * |Real.exp (-|x + h - y|) - Real.exp (-|x - y|)|)
        ≤ |h|⁻¹ * ((1 / 2 : ℝ) *
            (Real.exp (max (-|x + h - y|) (-|x - y|)) * |x + h - y - (x - y)|)) := by
          gcongr; exact hlip _ _
      _ ≤ |h|⁻¹ * ((1 / 2 : ℝ) * (Real.exp (-|x - y| + |h|) * |h|)) := by
          have : x + h - y - (x - y) = h := by ring
          rw [this]; gcongr
      _ = Real.exp |h| * ((1 / 2 : ℝ) * Real.exp (-|x - y|)) := by
          rw [Real.exp_add]
          field_simp [hh_abs_ne]
      _ ≤ Real.exp 1 * helmholtzKernel1D (x - y) := by
          rw [← helmholtzKernel1D_def]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh_abs.le)
            (helmholtzKernel1D_nonneg _)
  have hpoint : ∀ y : ℝ, y ≠ x →
      Tendsto (fun h : ℝ ↦ h⁻¹ * ((helmholtzKernel1D (x + h - y) -
          helmholtzKernel1D (x - y)) * f y))
        (𝓝[≠] 0) (𝓝 (helmholtzDerivKernel1D (x - y) * f y)) := by
    intro y hyx
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
    have hd : HasDerivAt (fun t ↦ helmholtzKernel1D (t - y))
        (helmholtzDerivKernel1D (x - y)) x := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ t in 𝓝 x,
            helmholtzKernel1D (t - y) = (1 / 2 : ℝ) * Real.exp (t - y) := by
          filter_upwards [eventually_lt_nhds (sub_lt_zero.mp hlt)] with t ht
          rw [helmholtzKernel1D_def, abs_of_neg (sub_neg.mpr ht), neg_neg]
        have hhd : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.exp (t - y))
            ((1 / 2 : ℝ) * Real.exp (x - y)) x := by
          simpa using ((hasDerivAt_id x).sub_const y).exp.const_mul (1 / 2 : ℝ)
        refine (hhd.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [helmholtzDerivKernel1D_def, sign_neg hlt, SignType.coe_neg_one, abs_of_neg hlt, neg_neg]
        ring
      · have hev : ∀ᶠ t in 𝓝 x,
            helmholtzKernel1D (t - y) = (1 / 2 : ℝ) * Real.exp (-(t - y)) := by
          filter_upwards [eventually_gt_nhds (sub_pos.mp hgt)] with t ht
          rw [helmholtzKernel1D_def, abs_of_pos (sub_pos.mpr ht)]
        have hhd : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.exp (-(t - y)))
            (-(1 / 2 : ℝ) * Real.exp (-(x - y))) x := by
          have := (((hasDerivAt_id x).sub_const y).neg.exp).const_mul (1 / 2 : ℝ)
          simpa [neg_mul] using this
        refine (hhd.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [helmholtzDerivKernel1D_def, sign_pos hgt, SignType.coe_one, abs_of_pos hgt]
        ring
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hcongr : (fun h : ℝ ↦ h⁻¹ * ((helmholtzKernel1D (x + h - y) -
          helmholtzKernel1D (x - y)) * f y)) =
        fun h : ℝ ↦ h⁻¹ • (helmholtzKernel1D (x + h - y) - helmholtzKernel1D (x - y)) * f y := by
      ext h
      simp only [smul_eq_mul, mul_assoc]
    rw [hcongr]
    exact hslope.mul_const (f y)
  have htend : Tendsto (fun h : ℝ ↦ h⁻¹ * (helmholtzConv1D f (x + h) - helmholtzConv1D f x))
      (𝓝[≠] 0) (𝓝 (helmholtzDerivConv1D f x)) := by
    have hrew : ∀ h : ℝ, h⁻¹ * (helmholtzConv1D f (x + h) - helmholtzConv1D f x) =
        ∫ y : ℝ, h⁻¹ * ((helmholtzKernel1D (x + h - y) - helmholtzKernel1D (x - y)) * f y) := by
      intro h
      rw [helmholtzConv1D_def, helmholtzConv1D_def,
        ← integral_sub (hf_int_sub (x + h)) (hf_int_sub x), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [Pi.sub_apply]; ring
    simp_rw [hrew]
    have hae_ne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := ae_iff.mpr (by simp)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ Real.exp 1 * helmholtzKernel1D (x - y) * |f y|) ?_ ?_ h_env ?_
    · exact Eventually.of_forall fun h ↦
        (((hf_int_sub (x + h)).sub (hf_int_sub x)).const_mul h⁻¹).aestronglyMeasurable.congr
          (.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
    · filter_upwards [h_slope_bound] with h hh
      filter_upwards [hae_ne] with y hyx
      rw [Real.norm_eq_abs, ← mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right (hh y hyx) (abs_nonneg _)
    · filter_upwards [hae_ne] with y hyx
      exact hpoint y hyx
  simpa only [smul_eq_mul] using htend

/-- Global continuity of `helmholtzConv1D f` for `f ∈ L^p(ℝ)` (`1 ≤ p ≤ ∞`). -/
theorem continuous_helmholtzConv1D_of_memLp {f : ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hf : MemLp f p (volume : Measure ℝ)) : Continuous (helmholtzConv1D f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_helmholtzConv1D_of_memLp hf x).continuousAt

/-- Global continuity of `helmholtzDerivConv1D f` for `f ∈ L^p(ℝ)` (`1 ≤ p ≤ ∞`). -/
theorem continuous_helmholtzDerivConv1D_of_memLp {f : ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hf : MemLp f p (volume : Measure ℝ)) : Continuous (helmholtzDerivConv1D f) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hf_int_sub (x₀ : ℝ) :
      Integrable (fun y ↦ helmholtzDerivKernel1D (x₀ - y) * f y) volume :=
    integrable_helmholtzDerivKernel1D_mul_of_memLp hf x₀
  have h_env : Integrable (fun y ↦ Real.exp 1 * helmholtzKernel1D (x - y) * |f y|) volume := by
    simpa only [mul_assoc] using ((integrable_helmholtzKernel1D_mul_of_memLp hf x).abs.congr
      (.of_forall fun y ↦ by simp [abs_mul, abs_of_nonneg (helmholtzKernel1D_nonneg _)])).const_mul
      (Real.exp 1)
  have hae_ne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := ae_iff.mpr (by simp)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ Real.exp 1 * helmholtzKernel1D (x - y) * |f y|) ?_ ?_ h_env ?_
  · exact Eventually.of_forall fun t ↦ (hf_int_sub t).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x one_pos] with t ht
    filter_upwards with y
    have hdist : |t - x| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using ht
    rw [Real.norm_eq_abs, abs_mul]
    calc |helmholtzDerivKernel1D (t - y)| * |f y|
        ≤ helmholtzKernel1D (t - y) * |f y| :=
          mul_le_mul_of_nonneg_right (abs_helmholtzDerivKernel1D_le _) (abs_nonneg _)
      _ ≤ (Real.exp 1 * helmholtzKernel1D (x - y)) * |f y| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [helmholtzKernel1D_def, helmholtzKernel1D_def]
          have htri : |x - y| ≤ |t - y| + |t - x| := by
            have := abs_add_le (t - y) (x - t)
            simpa [sub_add_sub_cancel, abs_sub_comm] using this
          calc (1 / 2 : ℝ) * Real.exp (-|t - y|)
              ≤ (1 / 2 : ℝ) * Real.exp (-|x - y| + |t - x|) := by gcongr; linarith
            _ = Real.exp |t - x| * ((1 / 2 : ℝ) * Real.exp (-|x - y|)) := by
                rw [Real.exp_add]; ring
            _ ≤ Real.exp 1 * ((1 / 2 : ℝ) * Real.exp (-|x - y|)) := by gcongr
      _ = Real.exp 1 * helmholtzKernel1D (x - y) * |f y| := by ring
  · filter_upwards [hae_ne] with y hyx
    have hcont : ContinuousAt (fun t : ℝ ↦ helmholtzDerivKernel1D (t - y) * f y) x := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hyx.symm) with hlt | hgt
      · have hev : ∀ᶠ t in 𝓝 x,
            helmholtzDerivKernel1D (t - y) * f y = (1 / 2 : ℝ) * Real.exp (t - y) * f y := by
          filter_upwards [eventually_lt_nhds (sub_lt_zero.mp hlt)] with t ht
          have hneg : t - y < 0 := sub_neg.mpr ht
          rw [helmholtzDerivKernel1D_def, sign_neg hneg, SignType.coe_neg_one, abs_of_neg hneg,
            neg_neg]
          ring
        refine ContinuousAt.congr ?_ (EventuallyEq.symm hev)
        exact (by fun_prop : Continuous fun t : ℝ ↦
          (1 / 2 : ℝ) * Real.exp (t - y) * f y).continuousAt
      · have hev : ∀ᶠ t in 𝓝 x,
            helmholtzDerivKernel1D (t - y) * f y = -(1 / 2 : ℝ) * Real.exp (-(t - y)) * f y := by
          filter_upwards [eventually_gt_nhds (sub_pos.mp hgt)] with t ht
          have hpos : 0 < t - y := sub_pos.mpr ht
          rw [helmholtzDerivKernel1D_def, sign_pos hpos, SignType.coe_one, abs_of_pos hpos]
          ring
        refine ContinuousAt.congr ?_ (EventuallyEq.symm hev)
        exact (by fun_prop : Continuous fun t : ℝ ↦
          -(1 / 2 : ℝ) * Real.exp (-(t - y)) * f y).continuousAt
    exact hcont.tendsto

/-! ### Bounded `L^p(ℝ) →L[ℝ] L^p(ℝ)` Helmholtz resolvent operators -/

theorem helmholtzConv1D_add_ae {f g : ℝ → ℝ} (x : ℝ)
    (hf : Integrable (fun y ↦ helmholtzKernel1D (x - y) * f y) volume)
    (hg : Integrable (fun y ↦ helmholtzKernel1D (x - y) * g y) volume) :
    helmholtzConv1D (fun y ↦ f y + g y) x = helmholtzConv1D f x + helmholtzConv1D g x := by
  simp_rw [helmholtzConv1D_def, mul_add]
  exact integral_add hf hg

theorem helmholtzConv1D_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    helmholtzConv1D (fun y ↦ c * f y) x = c * helmholtzConv1D f x := by
  simp_rw [helmholtzConv1D_def, mul_left_comm, integral_const_mul]

theorem helmholtzDerivConv1D_add {f g : ℝ → ℝ} (x : ℝ)
    (hf : Integrable (fun y ↦ helmholtzDerivKernel1D (x - y) * f y) volume)
    (hg : Integrable (fun y ↦ helmholtzDerivKernel1D (x - y) * g y) volume) :
    helmholtzDerivConv1D (fun y ↦ f y + g y) x =
      helmholtzDerivConv1D f x + helmholtzDerivConv1D g x := by
  simp_rw [helmholtzDerivConv1D_def, mul_add]
  exact integral_add hf hg

theorem helmholtzDerivConv1D_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    helmholtzDerivConv1D (fun y ↦ c * f y) x = c * helmholtzDerivConv1D f x := by
  simp_rw [helmholtzDerivConv1D_def, mul_left_comm, integral_const_mul]

private def helmholtzConv1DLinear (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ p (volume : Measure ℝ) where
  toFun f := (memLp_helmholtzConv1D Fact.out (Lp.memLp f)).toLp (helmholtzConv1D f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_helmholtzConv1D Fact.out (Lp.memLp (f + g))),
      Lp.coeFn_add ((memLp_helmholtzConv1D Fact.out (Lp.memLp f)).toLp (helmholtzConv1D f))
        ((memLp_helmholtzConv1D Fact.out (Lp.memLp g)).toLp (helmholtzConv1D g)),
      MemLp.coeFn_toLp (memLp_helmholtzConv1D Fact.out (Lp.memLp f)),
      MemLp.coeFn_toLp (memLp_helmholtzConv1D Fact.out (Lp.memLp g))] with x hx hadd hf hg
    rw [hx, hadd, Pi.add_apply, hf, hg]
    have hfg : (f + g : Lp ℝ p volume) =ᵐ[volume] fun y ↦ (f y : ℝ) + g y := Lp.coeFn_add f g
    rw [helmholtzConv1D_congr_ae hfg x]
    exact helmholtzConv1D_add_ae x (integrable_helmholtzKernel1D_mul_of_memLp (Lp.memLp f) x)
      (integrable_helmholtzKernel1D_mul_of_memLp (Lp.memLp g) x)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_helmholtzConv1D Fact.out (Lp.memLp (c • f))),
      Lp.coeFn_smul c ((memLp_helmholtzConv1D Fact.out (Lp.memLp f)).toLp (helmholtzConv1D f)),
      MemLp.coeFn_toLp (memLp_helmholtzConv1D Fact.out (Lp.memLp f))] with x hx hsm hf
    rw [RingHom.id_apply, hx, hsm, Pi.smul_apply, smul_eq_mul, hf]
    have hcf : (c • f : Lp ℝ p volume) =ᵐ[volume] fun y ↦ c * f y := Lp.coeFn_smul c f
    rw [helmholtzConv1D_congr_ae hcf x]
    exact helmholtzConv1D_smul c f x

private def helmholtzDerivConv1DLinear (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ p (volume : Measure ℝ) where
  toFun f := (memLp_helmholtzDerivConv1D Fact.out (Lp.memLp f)).toLp (helmholtzDerivConv1D f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_helmholtzDerivConv1D Fact.out (Lp.memLp (f + g))),
      Lp.coeFn_add ((memLp_helmholtzDerivConv1D Fact.out (Lp.memLp f)).toLp
          (helmholtzDerivConv1D f))
        ((memLp_helmholtzDerivConv1D Fact.out (Lp.memLp g)).toLp (helmholtzDerivConv1D g)),
      MemLp.coeFn_toLp (memLp_helmholtzDerivConv1D Fact.out (Lp.memLp f)),
      MemLp.coeFn_toLp (memLp_helmholtzDerivConv1D Fact.out (Lp.memLp g))] with x hx hadd hf hg
    rw [hx, hadd, Pi.add_apply, hf, hg]
    have hfg : (f + g : Lp ℝ p volume) =ᵐ[volume] fun y ↦ (f y : ℝ) + g y := Lp.coeFn_add f g
    rw [helmholtzDerivConv1D_congr_ae hfg x]
    exact helmholtzDerivConv1D_add x
      (integrable_helmholtzDerivKernel1D_mul_of_memLp (Lp.memLp f) x)
      (integrable_helmholtzDerivKernel1D_mul_of_memLp (Lp.memLp g) x)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_helmholtzDerivConv1D Fact.out (Lp.memLp (c • f))),
      Lp.coeFn_smul c ((memLp_helmholtzDerivConv1D Fact.out (Lp.memLp f)).toLp
          (helmholtzDerivConv1D f)),
      MemLp.coeFn_toLp (memLp_helmholtzDerivConv1D Fact.out (Lp.memLp f))] with x hx hsm hf
    rw [RingHom.id_apply, hx, hsm, Pi.smul_apply, smul_eq_mul, hf]
    have hcf : (c • f : Lp ℝ p volume) =ᵐ[volume] fun y ↦ c * f y := Lp.coeFn_smul c f
    rw [helmholtzDerivConv1D_congr_ae hcf x]
    exact helmholtzDerivConv1D_smul c f x

/-- Continuous linear convolution operator `f ↦ G * f` on `L^p(ℝ)` (`1 ≤ p ≤ ∞`) of operator
norm at most `1`. -/
def helmholtzConv1DL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  (helmholtzConv1DLinear p).mkContinuous 1 fun f ↦ by
    change ‖(memLp_helmholtzConv1D Fact.out (Lp.memLp f)).toLp (helmholtzConv1D f)‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
      (eLpNorm_helmholtzConv1D_le (Lp.aestronglyMeasurable f) Fact.out)

/-- Continuous linear derivative-convolution operator `f ↦ G' * f` on `L^p(ℝ)` (`1 ≤ p ≤ ∞`) of
operator norm at most `1`. -/
def helmholtzDerivConv1DL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  (helmholtzDerivConv1DLinear p).mkContinuous 1 fun f ↦ by
    change ‖(memLp_helmholtzDerivConv1D Fact.out (Lp.memLp f)).toLp
        (helmholtzDerivConv1D f)‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
      (eLpNorm_helmholtzDerivConv1D_le (Lp.aestronglyMeasurable f) Fact.out)

theorem coeFn_helmholtzConv1DL (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p (volume : Measure ℝ)) :
    (helmholtzConv1DL p f : ℝ → ℝ) =ᵐ[volume] helmholtzConv1D f := by
  change ((memLp_helmholtzConv1D Fact.out (Lp.memLp f)).toLp (helmholtzConv1D f) : ℝ → ℝ) =ᵐ[volume]
    helmholtzConv1D f
  exact MemLp.coeFn_toLp (memLp_helmholtzConv1D Fact.out (Lp.memLp f))

theorem coeFn_helmholtzDerivConv1DL (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume : Measure ℝ)) :
    (helmholtzDerivConv1DL p f : ℝ → ℝ) =ᵐ[volume] helmholtzDerivConv1D f := by
  change ((memLp_helmholtzDerivConv1D Fact.out (Lp.memLp f)).toLp
    (helmholtzDerivConv1D f) : ℝ → ℝ) =ᵐ[volume] helmholtzDerivConv1D f
  exact MemLp.coeFn_toLp (memLp_helmholtzDerivConv1D Fact.out (Lp.memLp f))

theorem norm_helmholtzConv1DL_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p (volume : Measure ℝ)) :
    ‖helmholtzConv1DL p f‖ ≤ ‖f‖ :=
  (helmholtzConv1DL p).le_opNorm f |>.trans <|
    mul_le_of_le_one_left (norm_nonneg f) (LinearMap.mkContinuous_norm_le _ zero_le_one _)

theorem norm_helmholtzDerivConv1DL_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume : Measure ℝ)) :
    ‖helmholtzDerivConv1DL p f‖ ≤ ‖f‖ :=
  (helmholtzDerivConv1DL p).le_opNorm f |>.trans <|
    mul_le_of_le_one_left (norm_nonneg f) (LinearMap.mkContinuous_norm_le _ zero_le_one _)

/-! ### Exponential exterior-tail estimates on half-lines -/

private lemma eLpNorm_exp_neg_sub_Ioi_le_one {b : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x : ℝ ↦ Real.exp (-(x - b))) p (volume.restrict (Ioi b)) ≤ 1 := by
  have hcont : Continuous fun x : ℝ ↦ Real.exp (-(x - b)) := by fun_prop
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hcont.aestronglyMeasurable, ← ENNReal.ofReal_one]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hx])
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hcont.aestronglyMeasurable]
    have hint_eq : ∫⁻ x in Ioi b, ‖Real.exp (-(x - b))‖ₑ ^ p.toReal =
        ENNReal.ofReal (1 / p.toReal) := by
      have hcongr : (fun x : ℝ ↦ ‖Real.exp (-(x - b))‖ₑ ^ p.toReal) =
          fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-p.toReal * (x - b))) := by
        ext x
        rw [Real.eNorm_of_nonneg (Real.exp_pos _).le,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hr0.le, ← Real.exp_mul]
        ring_nf
      have hfactor (x : ℝ) :
          Real.exp (-p.toReal * (x - b)) = Real.exp (p.toReal * b) * Real.exp (-p.toReal * x) := by
        rw [← Real.exp_add]; ring_nf
      have hint0 : IntegrableOn
          (fun x : ℝ ↦ Real.exp (p.toReal * b) * Real.exp (-p.toReal * x)) (Ioi b) volume :=
        (integrableOn_exp_mul_Ioi (a := -p.toReal) (by linarith) b).const_mul _
      have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-p.toReal * (x - b))) (Ioi b) volume :=
        hint0.congr_fun (fun x _ ↦ (hfactor x).symm) measurableSet_Ioi
      have hval : ∫ x in Ioi b, Real.exp (-p.toReal * (x - b)) = 1 / p.toReal := by
        calc ∫ x in Ioi b, Real.exp (-p.toReal * (x - b))
            = ∫ x in Ioi b, Real.exp (p.toReal * b) * Real.exp (-p.toReal * x) :=
              setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hfactor x
          _ = Real.exp (p.toReal * b) * ∫ x in Ioi b, Real.exp (-p.toReal * x) :=
              integral_const_mul _ _
          _ = Real.exp (p.toReal * b) * (-Real.exp (-p.toReal * b) / (-p.toReal)) := by
              rw [integral_exp_mul_Ioi (by linarith) b]
          _ = (Real.exp (p.toReal * b) * Real.exp (-p.toReal * b)) / p.toReal := by ring
          _ = 1 / p.toReal := by rw [← Real.exp_add]; simp
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ (Real.exp_pos _).le), hval]
    have hdiv : 1 / p.toReal ≤ 1 := by
      rw [div_le_one hr0]; exact hr
    rw [hint_eq]
    calc (ENNReal.ofReal (1 / p.toReal)) ^ (1 / p.toReal)
        ≤ (ENNReal.ofReal 1) ^ (1 / p.toReal) := by gcongr
      _ = 1 := by simp

private lemma eLpNorm_restrict_Ioi_kernelConv_le {K f : ℝ → ℝ}
    (hKm : Measurable K) (hKb : ∀ z, |K z| ≤ helmholtzKernel1D z)
    (hf : Integrable f volume) {a b : ℝ} (hab : a ≤ b) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y : ℝ, K (x - y) * f y) p (volume.restrict (Ioi b)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(b - a)) * ∫ y : ℝ, |f y|) +
        ENNReal.ofReal (∫ y in Ioi a, |f y|) := by
  let f₁ : ℝ → ℝ := (Iic a).indicator f
  let f₂ : ℝ → ℝ := (Ioi a).indicator f
  have hf₁ : Integrable f₁ volume := hf.indicator measurableSet_Iic
  have hf₂ : Integrable f₂ volume := hf.indicator measurableSet_Ioi
  have hKbd : ∀ z, |K z| ≤ 1 / 2 := fun z ↦ (hKb z).trans (helmholtzKernel1D_le_half z)
  let g₁ : ℝ → ℝ := fun x ↦ ∫ y : ℝ, K (x - y) * f₁ y
  let g₂ : ℝ → ℝ := fun x ↦ ∫ y : ℝ, K (x - y) * f₂ y
  have hg₁_eq : g₁ = f₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K := by
    ext x; dsimp only [g₁]; rw [convolution_def]; simp only [ContinuousLinearMap.mul_apply']
    exact integral_congr_ae (.of_forall fun y ↦ mul_comm _ _)
  have hg₂_eq : g₂ = f₂ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K := by
    ext x; dsimp only [g₂]; rw [convolution_def]; simp only [ContinuousLinearMap.mul_apply']
    exact integral_congr_ae (.of_forall fun y ↦ mul_comm _ _)
  have hg₁_m : AEStronglyMeasurable g₁ (volume.restrict (Ioi b)) := by
    rw [hg₁_eq]
    exact (hf₁.aestronglyMeasurable.convolution _ hKm.aestronglyMeasurable).restrict
  have hg₂_m : AEStronglyMeasurable g₂ (volume.restrict (Ioi b)) := by
    rw [hg₂_eq]
    exact (hf₂.aestronglyMeasurable.convolution _ hKm.aestronglyMeasurable).restrict
  have hsum : (fun x ↦ ∫ y : ℝ, K (x - y) * f y) = g₁ + g₂ := by
    ext x
    have hi₁ := integrable_kernel_mul_of_integrable hKm.aestronglyMeasurable hKbd hf₁ x
    have hi₂ := integrable_kernel_mul_of_integrable hKm.aestronglyMeasurable hKbd hf₂ x
    rw [Pi.add_apply, ← integral_add hi₁ hi₂]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ≤ a
    · simp [f₁, f₂, mem_Iic.mpr hy, not_lt.mpr hy]
    · have hy' : a < y := lt_of_not_ge hy
      simp [f₁, f₂, mem_Ioi.mpr hy', not_le.mpr hy']
  let C₀ : ℝ := (1 / 2 : ℝ) * Real.exp (-(b - a)) * ∫ y : ℝ, |f y|
  have hC₀_nonneg : 0 ≤ C₀ :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hg₁_le : eLpNorm g₁ p (volume.restrict (Ioi b)) ≤ ENNReal.ofReal C₀ := by
    have hpt : ∀ᵐ x ∂(volume.restrict (Ioi b)), ‖g₁ x‖ ≤ C₀ * Real.exp (-(x - b)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxb : b < x := mem_Ioi.mp hx
      calc ‖g₁ x‖
          ≤ ∫ y : ℝ, |K (x - y) * f₁ y| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun y : ℝ ↦ K (x - y) * f₁ y)
        _ ≤ ∫ y : ℝ, ((1 / 2 : ℝ) * Real.exp (-(x - a))) * |f y| := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
              (hf.abs.const_mul ((1 / 2 : ℝ) * Real.exp (-(x - a)))) (.of_forall fun y ↦ ?_)
            dsimp only
            by_cases hy : y ≤ a
            · have hxy_pos : 0 < x - y := by linarith
              have hle : |K (x - y)| ≤ (1 / 2 : ℝ) * Real.exp (-(x - a)) :=
                (hKb (x - y)).trans <| by
                  rw [helmholtzKernel1D_def, abs_of_pos hxy_pos]
                  gcongr
              rw [abs_mul]
              calc |K (x - y)| * |f₁ y|
                  = |K (x - y)| * |f y| := by simp [f₁, mem_Iic.mpr hy]
                _ ≤ ((1 / 2 : ℝ) * Real.exp (-(x - a))) * |f y| := by gcongr
            · have hfi : f₁ y = 0 := indicator_of_notMem (mt mem_Iic.mp hy) f
              rw [hfi, mul_zero, abs_zero]
              positivity
        _ = ((1 / 2 : ℝ) * Real.exp (-(x - a))) * ∫ y : ℝ, |f y| := integral_const_mul _ _
        _ = C₀ * Real.exp (-(x - b)) := by
            dsimp only [C₀]
            rw [show -(x - a) = -(b - a) + -(x - b) by ring, Real.exp_add]
            ring
    have hmono : eLpNorm g₁ p (volume.restrict (Ioi b)) ≤
        eLpNorm (fun x ↦ C₀ * Real.exp (-(x - b))) p (volume.restrict (Ioi b)) :=
      eLpNorm_mono_ae_real hg₁_m hpt
    have hsmul : (fun x : ℝ ↦ C₀ * Real.exp (-(x - b))) =
        C₀ • fun x : ℝ ↦ Real.exp (-(x - b)) := rfl
    calc eLpNorm g₁ p (volume.restrict (Ioi b))
        ≤ eLpNorm (C₀ • fun x : ℝ ↦ Real.exp (-(x - b))) p (volume.restrict (Ioi b)) := by
          rwa [hsmul] at hmono
      _ = ENNReal.ofReal C₀ *
            eLpNorm (fun x ↦ Real.exp (-(x - b))) p (volume.restrict (Ioi b)) := by
          rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hC₀_nonneg]
      _ ≤ ENNReal.ofReal C₀ * 1 := by gcongr; exact eLpNorm_exp_neg_sub_Ioi_le_one hp
      _ = ENNReal.ofReal C₀ := mul_one _
  have hg₂_le : eLpNorm g₂ p (volume.restrict (Ioi b)) ≤ ENNReal.ofReal (∫ y in Ioi a, |f y|) := by
    have hKb₁ : ∀ {q : ℝ≥0∞}, 1 ≤ q → eLpNorm K q volume ≤ 1 := fun {q} hq ↦
      (eLpNorm_mono_real hKm.aestronglyMeasurable fun z ↦ by
        simpa only [Real.norm_eq_abs] using hKb z).trans (eLpNorm_helmholtzKernel1D_le_one hq)
    have hmeas_ind : eLpNorm f₂ 1 volume = ENNReal.ofReal (∫ y in Ioi a, |f y|) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hf₂.aestronglyMeasurable]
      have hcongr : (fun y : ℝ ↦ ‖f₂ y‖ₑ) = (Ioi a).indicator (fun y ↦ ENNReal.ofReal |f y|) := by
        ext y
        by_cases hy : a < y
        · simp [f₂, mem_Ioi.mpr hy, Real.eNorm_eq_ofReal_abs]
        · simp [f₂, hy]
      rw [hcongr, lintegral_indicator measurableSet_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal hf.abs.integrableOn
          (.of_forall fun _ ↦ abs_nonneg _)]
    calc eLpNorm g₂ p (volume.restrict (Ioi b))
        ≤ eLpNorm g₂ p volume := eLpNorm_mono_measure g₂ Measure.restrict_le_self
      _ ≤ eLpNorm f₂ 1 volume := by
          rw [hg₂_eq]
          exact eLpNorm_conv_le_of_integrable_aux hKm.aestronglyMeasurable hKb₁
            hf₂.aestronglyMeasurable hp
      _ = ENNReal.ofReal (∫ y in Ioi a, |f y|) := hmeas_ind
  rw [hsum]
  exact (eLpNorm_add_le hp).trans (add_le_add hg₁_le hg₂_le)

private lemma eLpNorm_restrict_Iio_kernelConv_le {K f : ℝ → ℝ}
    (hKm : Measurable K) (hKb : ∀ z, |K z| ≤ helmholtzKernel1D z)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hKneg : ∀ z, K (-z) = s * K z)
    (hf : Integrable f volume)
    (hKc : Continuous fun x ↦ ∫ y : ℝ, K (x - y) * f (-y))
    {b a : ℝ} (hba : b ≤ a) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y : ℝ, K (x - y) * f y) p (volume.restrict (Iio b)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(a - b)) * ∫ y : ℝ, |f y|) +
        ENNReal.ofReal (∫ y in Iio a, |f y|) := by
  let f_neg : ℝ → ℝ := fun y ↦ f (-y)
  have hf_neg : Integrable f_neg volume := hf.comp_neg
  have hconv : (fun x ↦ s * ∫ y : ℝ, K (-x - y) * f_neg y) =
      fun x ↦ ∫ y : ℝ, K (x - y) * f y := by
    ext x
    rw [← integral_const_mul,
      ← integral_neg_eq_self (fun y : ℝ ↦ K (x - y) * f y) volume]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [f_neg]
    have hKeq : s * K (-x - y) = K (x - -y) := by
      have h1 := hKneg (x - -y)
      have h2 : -(x - -y) = -x - y := by ring
      rw [h2] at h1
      rcases hs with rfl | rfl <;> linarith
    rw [← mul_assoc, hKeq]
  have hIio : eLpNorm (fun x ↦ ∫ y : ℝ, K (x - y) * f y) p (volume.restrict (Iio b)) =
      eLpNorm (fun x ↦ ∫ y : ℝ, K (x - y) * f_neg y) p (volume.restrict (Ioi (-b))) := by
    have hmp : MeasurePreserving (fun x : ℝ ↦ -x)
        (volume.restrict (Iio b)) (volume.restrict (Ioi (-b))) := by
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi (-b) = Iio b := by ext x; simp
      rw [← hpre]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage measurableSet_Ioi
    have hm : AEStronglyMeasurable (fun x ↦ ∫ y : ℝ, K (x - y) * f_neg y)
        (volume.restrict (Ioi (-b))) := hKc.aestronglyMeasurable
    rw [← hconv]
    have hs_eq : eLpNorm (fun x ↦ s * ∫ y : ℝ, K (-x - y) * f_neg y) p
          (volume.restrict (Iio b)) =
        eLpNorm (fun x ↦ ∫ y : ℝ, K (-x - y) * f_neg y) p (volume.restrict (Iio b)) := by
      rcases hs with rfl | rfl
      · simp
      · have hneg : (fun x ↦ (-1 : ℝ) * ∫ y : ℝ, K (-x - y) * f_neg y) =
            -(fun x ↦ ∫ y : ℝ, K (-x - y) * f_neg y) := funext fun _ ↦ neg_one_mul _
        rw [hneg, eLpNorm_neg]
    rw [hs_eq]
    exact eLpNorm_comp_measurePreserving (f := fun x : ℝ ↦ -x) hm hmp
  have hint_abs : ∫ y : ℝ, |f_neg y| = ∫ y : ℝ, |f y| :=
    integral_neg_eq_self (fun y : ℝ ↦ |f y|) volume
  have hint_Ioi : ∫ y in Ioi (-a), |f_neg y| = ∫ y in Iio a, |f y| := by
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Iio a = Ioi (-a) := by ext y; simp
    rw [← hpre]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun y : ℝ ↦ |f y|) (Iio a)
  rw [hIio]
  simpa only [sub_neg_eq_add, neg_add_eq_sub, hint_abs, hint_Ioi] using
    eLpNorm_restrict_Ioi_kernelConv_le hKm hKb hf_neg (neg_le_neg hba) hp

/-- Exponential exterior-tail `L^p` bound for `G * f` on `(b, ∞)` when `a ≤ b`:
`‖G * f‖_{L^p(b, ∞)} ≤ (1 / 2) exp (-(b - a)) ‖f‖_{L¹} + ∫_{(a, ∞)} |f|`. -/
theorem eLpNorm_restrict_Ioi_helmholtzConv1D_le {f : ℝ → ℝ} (hf : Integrable f volume)
    {a b : ℝ} (hab : a ≤ b) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (helmholtzConv1D f) p (volume.restrict (Ioi b)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(b - a)) * ∫ y : ℝ, |f y|) +
        ENNReal.ofReal (∫ y in Ioi a, |f y|) :=
  eLpNorm_restrict_Ioi_kernelConv_le measurable_helmholtzKernel1D (fun z ↦ by
    rw [abs_of_nonneg (helmholtzKernel1D_nonneg z)]) hf hab hp

/-- Exponential exterior-tail `L^p` bound for `G' * f` on `(b, ∞)` when `a ≤ b`:
`‖G' * f‖_{L^p(b, ∞)} ≤ (1 / 2) exp (-(b - a)) ‖f‖_{L¹} + ∫_{(a, ∞)} |f|`. -/
theorem eLpNorm_restrict_Ioi_helmholtzDerivConv1D_le {f : ℝ → ℝ} (hf : Integrable f volume)
    {a b : ℝ} (hab : a ≤ b) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (helmholtzDerivConv1D f) p (volume.restrict (Ioi b)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(b - a)) * ∫ y : ℝ, |f y|) +
        ENNReal.ofReal (∫ y in Ioi a, |f y|) :=
  eLpNorm_restrict_Ioi_kernelConv_le measurable_helmholtzDerivKernel1D
    abs_helmholtzDerivKernel1D_le hf hab hp

/-- Exponential exterior-tail `L^p` bound for `G * f` on `(-∞, b)` when `b ≤ a`. -/
theorem eLpNorm_restrict_Iio_helmholtzConv1D_le {f : ℝ → ℝ} (hf : Integrable f volume)
    {b a : ℝ} (hba : b ≤ a) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (helmholtzConv1D f) p (volume.restrict (Iio b)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(a - b)) * ∫ y : ℝ, |f y|) +
        ENNReal.ofReal (∫ y in Iio a, |f y|) := by
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  exact eLpNorm_restrict_Iio_kernelConv_le measurable_helmholtzKernel1D
    (fun z ↦ by rw [abs_of_nonneg (helmholtzKernel1D_nonneg z)]) (Or.inl rfl)
    (fun z ↦ by rw [one_mul, helmholtzKernel1D_neg]) hf
    (continuous_helmholtzConv1D_of_memLp (memLp_one_iff_integrable.mpr hf.comp_neg)) hba hp

/-- Exponential exterior-tail `L^p` bound for `G' * f` on `(-∞, b)` when `b ≤ a`. -/
theorem eLpNorm_restrict_Iio_helmholtzDerivConv1D_le {f : ℝ → ℝ} (hf : Integrable f volume)
    {b a : ℝ} (hba : b ≤ a) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (helmholtzDerivConv1D f) p (volume.restrict (Iio b)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(a - b)) * ∫ y : ℝ, |f y|) +
        ENNReal.ofReal (∫ y in Iio a, |f y|) := by
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  exact eLpNorm_restrict_Iio_kernelConv_le measurable_helmholtzDerivKernel1D
    abs_helmholtzDerivKernel1D_le (Or.inr rfl)
    (fun z ↦ by rw [neg_one_mul, helmholtzDerivKernel1D_neg]) hf
    (continuous_helmholtzDerivConv1D_of_memLp (memLp_one_iff_integrable.mpr hf.comp_neg)) hba hp

end RealLineHelmholtz
