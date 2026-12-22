/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.LogConcave
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.StudentT.Basic

import PaperLib.Analysis.SpecialFunctions.GammaBinet
import PaperLib.Analysis.SpecialFunctions.GammaReflection
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Pearson Type IV Distribution

This module defines the standardized Pearson Type IV probability distribution on `ℝ` with shape
parameter `a > 1 / 2` and skewness parameter `s : ℝ`, together with its normalizing constant,
real- and `ℝ≥0∞`-valued densities, probability measure, symmetry and Student-$t$ specialization,
mean and variance, unique mode, and log-concavity / log-convexity regimes.

## Main declarations

* `ProbabilityTheory.pearsonIVConst`: normalizing constant for `1 / 2 < a` (`0` otherwise).
* `ProbabilityTheory.pearsonIVPDFReal`, `ProbabilityTheory.pearsonIVPDF`: real- and
  `ℝ≥0∞`-valued densities.
* `ProbabilityTheory.pearsonIVMeasure`: Pearson Type IV measure on `ℝ`, with
  `ProbabilityTheory.isProbabilityMeasure_pearsonIVMeasure` (`1 / 2 < a`) and unconditional
  `ProbabilityTheory.isFiniteMeasure_pearsonIVMeasure`.
* `ProbabilityTheory.integral_exp_mul_cos_sq_rpow`,
  `ProbabilityTheory.integral_pearsonIVPDFReal`: exact trigonometric and density normalizations.
* `ProbabilityTheory.pearsonIVMeasure_map_neg`: reflection symmetry sending `s` to `-s`.
* `ProbabilityTheory.pearsonIVMeasure_zero_eq_map_studentTMeasure`: Student-$t$ specialization at
  `s = 0`.
* `ProbabilityTheory.integral_id_pearsonIVMeasure`,
  `ProbabilityTheory.variance_id_pearsonIVMeasure`: mean (`1 < a`) and variance (`3 / 2 < a`).
* `ProbabilityTheory.pearsonIVPDFReal_le_mode`, `ProbabilityTheory.pearsonIVPDFReal_lt_mode_of_ne`:
  unique global mode at `m = s / (2 * a)`.
* `ProbabilityTheory.logConcaveOn_pearsonIVPDFReal`,
  `ProbabilityTheory.logConvexOn_pearsonIVPDFReal_Iic`,
  `ProbabilityTheory.logConvexOn_pearsonIVPDFReal_Ici`: log-concavity on `[m - D, m + D]` and
  log-convexity on `(-∞, m - D]` and `[m + D, ∞)` where `D = √(1 + m ^ 2)`.

All proofs use only standard Lean axioms.
-/

namespace ProbabilityTheory

public section

noncomputable section

open Complex Real Filter Set Topology MeasureTheory intervalIntegral
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Normalizing Constant -/

/-- The normalizing constant of the standardized Pearson Type IV density with parameters
`a > 1 / 2` and `s : ℝ`; defined to be `0` when `a ≤ 1 / 2`. -/
def pearsonIVConst (a s : ℝ) : ℝ :=
  if 1 / 2 < a then
    4 ^ (a - 1) * ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 /
      (Real.pi * Real.Gamma (2 * a - 1))
  else 0

/-- Definitional unfolding of `pearsonIVConst`. -/
theorem pearsonIVConst_def (a s : ℝ) :
    pearsonIVConst a s =
      if 1 / 2 < a then
        4 ^ (a - 1) * ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 /
          (Real.pi * Real.Gamma (2 * a - 1))
      else 0 := by
  unfold pearsonIVConst
  rfl

/-- Inside the valid parameter range `1 / 2 < a`, `pearsonIVConst` equals its closed-form Gamma
expression. -/
theorem pearsonIVConst_of_gt {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    pearsonIVConst a s =
      4 ^ (a - 1) * ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 /
        (Real.pi * Real.Gamma (2 * a - 1)) := by
  rw [pearsonIVConst_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)

/-- Outside the valid parameter range `a ≤ 1 / 2`, `pearsonIVConst` vanishes. -/
theorem pearsonIVConst_of_le {a : ℝ} (ha : a ≤ 1 / 2) (s : ℝ) : pearsonIVConst a s = 0 := by
  rw [pearsonIVConst_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim ((not_lt.mpr ha) h)

/-- Legendre duplication presentation of `pearsonIVConst` for `1 / 2 < a`:
`pearsonIVConst a s = ‖Complex.Gamma (a - i * s / 2)‖ ^ 2 / (Γ a * Γ (a - 1 / 2) * Γ (1 / 2))`. -/
theorem pearsonIVConst_eq_duplication {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    pearsonIVConst a s =
      ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 /
        (Real.Gamma a * Real.Gamma (a - 1 / 2) * Real.Gamma (1 / 2)) := by
  have ha0 : 0 < a := by linarith
  have hah : 0 < a - 1 / 2 := by linarith
  have ha2 : 0 < 2 * a - 1 := by linarith
  rw [pearsonIVConst_of_gt ha]
  have hdup := Real.Gamma_mul_Gamma_add_half (a - 1 / 2)
  rw [show a - 1 / 2 + 1 / 2 = a by ring, show 2 * (a - 1 / 2) = 2 * a - 1 by ring,
    show 1 - (2 * a - 1) = -(2 * (a - 1)) by ring, Real.rpow_neg zero_le_two,
    show (2 : ℝ) ^ (2 * (a - 1)) = 4 ^ (a - 1) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]] at hdup
  have h4 : (4 : ℝ) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hprod : Real.Gamma a * Real.Gamma (a - 1 / 2) * 4 ^ (a - 1) =
      Real.Gamma (2 * a - 1) * Real.sqrt Real.pi := by
    rw [mul_comm (Real.Gamma a), hdup]; field_simp [h4]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [Real.Gamma_one_half_eq, div_eq_div_iff
    (mul_ne_zero Real.pi_ne_zero (Real.Gamma_pos_of_pos ha2).ne')
    (mul_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos ha0).ne'
      (Real.Gamma_pos_of_pos hah).ne') (Real.sqrt_ne_zero'.mpr Real.pi_pos))]
  calc 4 ^ (a - 1) * ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 *
        (Real.Gamma a * Real.Gamma (a - 1 / 2) * Real.sqrt Real.pi)
      = ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 *
          (Real.Gamma a * Real.Gamma (a - 1 / 2) * 4 ^ (a - 1)) * Real.sqrt Real.pi := by ring
    _ = ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 *
          (Real.Gamma (2 * a - 1) * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by
        rw [hprod]; ring
    _ = ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 *
          (Real.pi * Real.Gamma (2 * a - 1)) := by rw [hsq]; ring

private lemma complex_gamma_sub_im_ne_zero {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Complex.Gamma ((a : ℂ) - (s : ℝ) * Complex.I) ≠ 0 := by
  refine Complex.Gamma_ne_zero (Complex.ne_neg_natCast_of_re_pos ?_)
  simpa using ha

/-- The normalizing constant is strictly positive when `1 / 2 < a`. -/
theorem pearsonIVConst_pos {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) : 0 < pearsonIVConst a s := by
  rw [pearsonIVConst_of_gt ha]
  have hG : Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I) ≠ 0 :=
    complex_gamma_sub_im_ne_zero (by linarith) (s / 2)
  have hnorm : 0 < ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ :=
    norm_pos_iff.mpr hG
  have hden : 0 < Real.pi * Real.Gamma (2 * a - 1) :=
    mul_pos Real.pi_pos (Real.Gamma_pos_of_pos (by linarith))
  positivity

/-- The normalizing constant is nonnegative for all parameter values. -/
theorem pearsonIVConst_nonneg (a s : ℝ) : 0 ≤ pearsonIVConst a s := by
  rcases lt_or_ge (1 / 2) a with ha | ha
  · exact (pearsonIVConst_pos ha s).le
  · rw [pearsonIVConst_of_le ha]

/-- The normalizing constant is even in the skewness parameter `s`. -/
@[simp]
theorem pearsonIVConst_neg (a s : ℝ) : pearsonIVConst a (-s) = pearsonIVConst a s := by
  rcases lt_or_ge (1 / 2) a with ha | ha
  · rw [pearsonIVConst_of_gt ha, pearsonIVConst_of_gt ha]
    have hconj :
        (a : ℂ) - ((-s / 2 : ℝ) : ℂ) * Complex.I =
          starRingEnd ℂ ((a : ℂ) - (s / 2 : ℝ) * Complex.I) := by
      rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [hconj, Complex.Gamma_conj, Complex.norm_conj]
  · rw [pearsonIVConst_of_le ha, pearsonIVConst_of_le ha]

/-- Explicit closed form of the normalizing constant at `a = 1`. -/
theorem pearsonIVConst_one_left (s : ℝ) :
    pearsonIVConst 1 s =
      if s = 0 then Real.pi⁻¹
      else s / (Real.exp (Real.pi * s / 2) - Real.exp (-(Real.pi * s / 2))) := by
  have ha : (1 / 2 : ℝ) < 1 := by norm_num
  rw [pearsonIVConst_of_gt ha]
  have h4 : (4 : ℝ) ^ ((1 : ℝ) - 1) = 1 := by norm_num
  have hG1 : Real.Gamma (2 * (1 : ℝ) - 1) = 1 := by
    rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one]
  rw [h4, one_mul, hG1, mul_one]
  by_cases hs : s = 0
  · subst hs
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs h))]
    set y : ℝ := s / 2
    have hy : y ≠ 0 := div_ne_zero hs two_ne_zero
    have href := Complex.Gamma_one_add_mul_Gamma_one_sub_pure_im hy
    have hconj : (1 : ℂ) + (y : ℂ) * Complex.I =
        starRingEnd ℂ ((1 : ℂ) - (y : ℂ) * Complex.I) := by
      rw [map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, Complex.Gamma_conj, Complex.conj_mul'] at href
    have hnorm : ‖Complex.Gamma ((1 : ℂ) - (y : ℂ) * Complex.I)‖ ^ 2 =
        Real.pi * y / Real.sinh (Real.pi * y) :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using href)
    change ‖Complex.Gamma ((1 : ℂ) - (y : ℂ) * Complex.I)‖ ^ 2 / Real.pi = _
    rw [hnorm, Real.sinh_eq, show Real.pi * y = Real.pi * s / 2 by simp [y]; ring]
    have hexp_ne : Real.exp (Real.pi * s / 2) - Real.exp (-(Real.pi * s / 2)) ≠ 0 := by
      intro h0
      have hinj := Real.exp_injective (sub_eq_zero.mp h0)
      have : Real.pi * s = 0 := by linarith
      exact hs ((mul_eq_zero.mp this).resolve_left Real.pi_ne_zero)
    field_simp [Real.pi_ne_zero, hexp_ne]

/-! ### 2. Real and Extended Densities and Measure -/

/-- The real-valued density of the standardized Pearson Type IV distribution with parameters
`a > 1 / 2` and `s : ℝ`; defined to be `0` when `a ≤ 1 / 2`. -/
def pearsonIVPDFReal (a s x : ℝ) : ℝ :=
  if 1 / 2 < a then
    pearsonIVConst a s * Real.exp (s * Real.arctan x) / (1 + x ^ 2) ^ a
  else 0

/-- Definitional unfolding of `pearsonIVPDFReal`. -/
theorem pearsonIVPDFReal_def (a s x : ℝ) :
    pearsonIVPDFReal a s x =
      if 1 / 2 < a then
        pearsonIVConst a s * Real.exp (s * Real.arctan x) / (1 + x ^ 2) ^ a
      else 0 := by
  unfold pearsonIVPDFReal
  rfl

/-- Inside the valid parameter range `1 / 2 < a`, `pearsonIVPDFReal` equals its formula. -/
theorem pearsonIVPDFReal_of_gt {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    pearsonIVPDFReal a s x =
      pearsonIVConst a s * Real.exp (s * Real.arctan x) / (1 + x ^ 2) ^ a := by
  rw [pearsonIVPDFReal_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)

/-- Outside the valid parameter range `a ≤ 1 / 2`, `pearsonIVPDFReal` vanishes. -/
theorem pearsonIVPDFReal_of_le {a : ℝ} (ha : a ≤ 1 / 2) (s x : ℝ) :
    pearsonIVPDFReal a s x = 0 := by
  rw [pearsonIVPDFReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim ((not_lt.mpr ha) h)

/-- The Pearson Type IV real density is strictly positive everywhere when `1 / 2 < a`. -/
theorem pearsonIVPDFReal_pos {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    0 < pearsonIVPDFReal a s x := by
  rw [pearsonIVPDFReal_of_gt ha]
  have hc := pearsonIVConst_pos ha s
  positivity

/-- The Pearson Type IV real density is nonnegative for all parameters and points. -/
theorem pearsonIVPDFReal_nonneg (a s x : ℝ) : 0 ≤ pearsonIVPDFReal a s x := by
  rcases lt_or_ge (1 / 2) a with ha | ha
  · exact (pearsonIVPDFReal_pos ha s x).le
  · rw [pearsonIVPDFReal_of_le ha]

private lemma pearsonIVPDFReal_neg (a s x : ℝ) :
    pearsonIVPDFReal a s (-x) = pearsonIVPDFReal a (-s) x := by
  rcases lt_or_ge (1 / 2) a with ha | ha
  · rw [pearsonIVPDFReal_of_gt ha, pearsonIVPDFReal_of_gt ha, pearsonIVConst_neg,
      Real.arctan_neg, mul_neg, neg_mul, neg_sq]
  · rw [pearsonIVPDFReal_of_le ha, pearsonIVPDFReal_of_le ha]

private lemma continuous_pearsonIVPDFReal (a s : ℝ) : Continuous (pearsonIVPDFReal a s) := by
  rcases lt_or_ge (1 / 2) a with ha | ha
  · have hfn : pearsonIVPDFReal a s = fun x ↦
        pearsonIVConst a s * Real.exp (s * Real.arctan x) / (1 + x ^ 2) ^ a :=
      funext (pearsonIVPDFReal_of_gt ha s)
    rw [hfn]
    refine (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul Real.continuous_arctan))).div ?_ (fun x ↦ by positivity)
    exact Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)
  · have hfn : pearsonIVPDFReal a s = fun _ ↦ (0 : ℝ) :=
      funext (pearsonIVPDFReal_of_le ha s)
    rw [hfn]
    exact continuous_const

/-- The real-valued Pearson Type IV density is Borel measurable. -/
@[fun_prop]
theorem measurable_pearsonIVPDFReal (a s : ℝ) : Measurable (pearsonIVPDFReal a s) :=
  (continuous_pearsonIVPDFReal a s).measurable

private lemma exp_mul_arctan_le (s x : ℝ) :
    Real.exp (s * Real.arctan x) ≤ Real.exp (|s| * (Real.pi / 2)) := by
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩)
    (abs_nonneg s)

/-- The real-valued Pearson Type IV density is Lebesgue integrable on `ℝ` for every `(a, s)`. -/
theorem integrable_pearsonIVPDFReal (a s : ℝ) : Integrable (pearsonIVPDFReal a s) := by
  rcases lt_or_ge (1 / 2) a with ha | ha
  · have hmaj : Integrable (fun x : ℝ ↦
        pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) * (1 + x ^ 2) ^ (-a)) :=
      (TauCeti.integrable_one_add_sq_rpow ha).const_mul _
    refine hmaj.mono' (measurable_pearsonIVPDFReal a s).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (pearsonIVPDFReal_nonneg a s x), pearsonIVPDFReal_of_gt ha,
      div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_mul_arctan_le s x) (pearsonIVConst_nonneg a s))
      (Real.rpow_nonneg (by positivity) _)
  · have hfn : pearsonIVPDFReal a s = fun _ ↦ (0 : ℝ) :=
      funext (pearsonIVPDFReal_of_le ha s)
    rw [hfn]
    exact integrable_zero ℝ ℝ volume

/-- The `ℝ≥0∞`-valued density of the standardized Pearson Type IV distribution. -/
def pearsonIVPDF (a s x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (pearsonIVPDFReal a s x)

/-- Application formula for `pearsonIVPDF`. -/
@[simp]
theorem pearsonIVPDF_apply (a s x : ℝ) :
    pearsonIVPDF a s x = ENNReal.ofReal (pearsonIVPDFReal a s x) := by
  unfold pearsonIVPDF
  rfl

private lemma pearsonIVPDF_neg (a s x : ℝ) : pearsonIVPDF a s (-x) = pearsonIVPDF a (-s) x := by
  simp only [pearsonIVPDF_apply, pearsonIVPDFReal_neg]

/-- The standardized Pearson Type IV measure on `ℝ` with shape `a` and skewness `s`.
For `a ≤ 1 / 2`, this is the zero measure. -/
def pearsonIVMeasure (a s : ℝ) : Measure ℝ :=
  volume.withDensity (pearsonIVPDF a s)

/-- Defining `withDensity` presentation of `pearsonIVMeasure`. -/
theorem pearsonIVMeasure_def (a s : ℝ) :
    pearsonIVMeasure a s = volume.withDensity (pearsonIVPDF a s) := by
  unfold pearsonIVMeasure
  rfl

/-! ### 3. Trigonometric Normalization and Total Mass -/

private noncomputable def pearsonIVTrigInt (a s : ℝ) : ℝ :=
  ∫ y in (-Real.pi / 2)..(Real.pi / 2), Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1)

private lemma image_sin_Ioo :
    Real.sin '' Ioo (-Real.pi / 2) (Real.pi / 2) = Ioo (-1 : ℝ) 1 := by
  ext t
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring] at hy1
    refine ⟨?_, ?_⟩
    · simpa [Real.sin_neg, Real.sin_pi_div_two] using
        Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hy1.le, hy2.le⟩ hy1
    · simpa [Real.sin_pi_div_two] using
        Real.strictMonoOn_sin ⟨hy1.le, hy2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hy2
  · rintro ⟨ht1, ht2⟩
    refine ⟨Real.arcsin t, ⟨?_, Real.arcsin_lt_pi_div_two.mpr ht2⟩,
      Real.sin_arcsin ht1.le ht2.le⟩
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring]
    exact Real.neg_pi_div_two_lt_arcsin.mpr ht1

private lemma injOn_sin_Ioo : InjOn Real.sin (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
  Real.strictMonoOn_sin.injOn.mono fun _ hy ↦
    Set.mem_Icc.mpr ⟨by linarith [hy.1], hy.2.le⟩

private lemma abs_deriv_sin_smul_one_sub_sq {a y : ℝ}
    (hy : y ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    |Real.cos y| • (1 - Real.sin y ^ 2) ^ (a - 3 / 2) = (Real.cos y ^ 2) ^ (a - 1) := by
  have hcos : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo (by simpa [neg_div] using hy)
  have hcos_sq : 0 < Real.cos y ^ 2 := pow_pos hcos 2
  have hcos_half : Real.cos y = (Real.cos y ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hcos.le]
  rw [smul_eq_mul, abs_of_pos hcos, ← Real.cos_sq' y]
  conv_lhs => lhs; rw [hcos_half]
  rw [← Real.rpow_add hcos_sq]
  ring_nf

private lemma integrableOn_cos_sq_rpow {a : ℝ} (ha : 1 / 2 < a) :
    IntegrableOn (fun y : ℝ ↦ (Real.cos y ^ 2) ^ (a - 1)) (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  have h0 : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (a - 3 / 2)) (Ioo (-1) 1) := by
    simpa only [show a - 1 / 2 - 1 = a - 3 / 2 by ring] using
      TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := a - 1 / 2) (by linarith)
  rw [← image_sin_Ioo] at h0
  have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun y _ ↦ (Real.hasDerivAt_sin y).hasDerivWithinAt) injOn_sin_Ioo _).mp h0
  exact h1.congr_fun (fun y hy ↦ abs_deriv_sin_smul_one_sub_sq hy) measurableSet_Ioo

private lemma intervalIntegrable_exp_mul_cos_sq_rpow {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1)) volume
      (-Real.pi / 2) (Real.pi / 2) := by
  have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hcos := (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr (integrableOn_cos_sq_rpow ha)
  exact hcos.continuousOn_mul (by fun_prop)

private lemma integral_cos_sq_rpow_eq_beta {a : ℝ} (ha : 1 / 2 < a) :
    pearsonIVTrigInt a 0 = beta (1 / 2) (a - 1 / 2) := by
  have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hint_eq : pearsonIVTrigInt a 0 =
      ∫ y in Ioo (-Real.pi / 2) (Real.pi / 2), (Real.cos y ^ 2) ^ (a - 1) := by
    rw [pearsonIVTrigInt, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by simp
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun y _ ↦ (Real.hasDerivAt_sin y).hasDerivWithinAt) injOn_sin_Ioo
    (fun t : ℝ ↦ (1 - t ^ 2) ^ (a - 3 / 2))
  rw [image_sin_Ioo] at hsub
  have hcongr : (∫ y in Ioo (-Real.pi / 2) (Real.pi / 2),
      |Real.cos y| • (1 - Real.sin y ^ 2) ^ (a - 3 / 2)) =
      ∫ y in Ioo (-Real.pi / 2) (Real.pi / 2), (Real.cos y ^ 2) ^ (a - 1) :=
    setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ abs_deriv_sin_smul_one_sub_sq hy
  rw [hint_eq, ← hcongr, ← hsub]
  simpa only [show a - 1 / 2 - 1 = a - 3 / 2 by ring] using
    TauCeti.integral_Ioo_one_sub_sq_rpow (a := a - 1 / 2) (by linarith)

private lemma pearsonIVConst_zero_eq_inv_beta {a : ℝ} (ha : 1 / 2 < a) :
    pearsonIVConst a 0 = (beta (1 / 2) (a - 1 / 2))⁻¹ := by
  rw [pearsonIVConst_of_gt ha]
  have hG_norm : ‖Complex.Gamma ((a : ℂ) - ((0 / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      Real.Gamma a ^ 2 := by
    simp only [zero_div, ofReal_zero, zero_mul, sub_zero, Complex.Gamma_ofReal, Complex.norm_real]
    rw [Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos (by linarith))]
  rw [hG_norm, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 / 2 : ℝ) + (a - 1 / 2) = a by ring, inv_div]
  have hdup := Real.Gamma_mul_Gamma_add_half (a - 1 / 2)
  rw [show a - 1 / 2 + 1 / 2 = a by ring, show 2 * (a - 1 / 2) = 2 * a - 1 by ring] at hdup
  have h4 : (4 : ℝ) ^ (a - 1) = (2 : ℝ) ^ (2 * a - 2) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hpow : (2 : ℝ) ^ (2 * a - 2) * (2 : ℝ) ^ (1 - (2 * a - 1)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf; exact Real.rpow_zero 2
  have hGh : Real.Gamma (a - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (2 * a - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi : Real.pi = √Real.pi * √Real.pi := (Real.mul_self_sqrt Real.pi_pos.le).symm
  rw [h4, eq_div_iff (mul_ne_zero hsqrt hGh)]
  calc
    (2 : ℝ) ^ (2 * a - 2) * Real.Gamma a ^ 2 / (Real.pi * Real.Gamma (2 * a - 1)) *
        (√Real.pi * Real.Gamma (a - 1 / 2))
      = (2 : ℝ) ^ (2 * a - 2) * Real.Gamma a * (Real.Gamma (a - 1 / 2) * Real.Gamma a) *
          √Real.pi / (Real.pi * Real.Gamma (2 * a - 1)) := by ring
    _ = ((2 : ℝ) ^ (2 * a - 2) * (2 : ℝ) ^ (1 - (2 * a - 1))) * Real.Gamma a *
          (√Real.pi * √Real.pi) * Real.Gamma (2 * a - 1) / (Real.pi * Real.Gamma (2 * a - 1)) := by
          rw [hdup]; ring
    _ = Real.Gamma a := by
          rw [hpow, ← hpi, one_mul]; field_simp [hG2, Real.pi_ne_zero]

private lemma pearsonIVTrigInt_zero {a : ℝ} (ha : 1 / 2 < a) :
    pearsonIVTrigInt a 0 = (pearsonIVConst a 0)⁻¹ := by
  rw [integral_cos_sq_rpow_eq_beta ha, pearsonIVConst_zero_eq_inv_beta ha, inv_inv]

private lemma pearsonIVTrigInt_add_one {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    pearsonIVTrigInt (a + 1) s =
      2 * a * (2 * a - 1) / (4 * a ^ 2 + s ^ 2) * pearsonIVTrigInt a s := by
  let H : ℝ → ℝ := fun y ↦
    Real.exp (s * y) *
      (s * (Real.cos y ^ 2) ^ a + 2 * a * (Real.cos y ^ 2) ^ (a - 1 / 2) * Real.sin y)
  have ha0 : 0 < a := by linarith
  have ha12 : 0 < a - 1 / 2 := by linarith
  have hcont : ContinuousOn H (Icc (-Real.pi / 2) (Real.pi / 2)) := by
    refine Continuous.continuousOn ((Real.continuous_exp.comp (by fun_prop)).mul ?_)
    refine (continuous_const.mul ((Real.continuous_cos.pow 2).rpow_const
      fun _ ↦ Or.inr ha0.le)).add ?_
    exact (continuous_const.mul ((Real.continuous_cos.pow 2).rpow_const
      fun _ ↦ Or.inr ha12.le)).mul Real.continuous_sin
  have hderiv : ∀ y ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      HasDerivAt H
        ((4 * a ^ 2 + s ^ 2) * (Real.exp (s * y) * (Real.cos y ^ 2) ^ a) -
          2 * a * (2 * a - 1) * (Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1))) y := by
    intro y hy
    have hcos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo (by simpa [neg_div] using hy)
    have hcos_sq : 0 < Real.cos y ^ 2 := pow_pos hcos 2
    have h1 : HasDerivAt (fun t ↦ Real.exp (s * t)) (s * Real.exp (s * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul s).exp
    have hcos_sq_d : HasDerivAt (fun t ↦ Real.cos t ^ 2) (2 * Real.cos y * (-Real.sin y)) y := by
      refine ((Real.hasDerivAt_cos y).pow 2).congr_deriv ?_; ring
    have hpow1 : HasDerivAt (fun t ↦ (Real.cos t ^ 2) ^ a)
        (a * (Real.cos y ^ 2) ^ (a - 1) * (2 * Real.cos y * (-Real.sin y))) y := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (Or.inl hcos_sq.ne')).comp y hcos_sq_d
    have hpow2 : HasDerivAt (fun t ↦ (Real.cos t ^ 2) ^ (a - 1 / 2))
        ((a - 1 / 2) * (Real.cos y ^ 2) ^ (a - 3 / 2) * (2 * Real.cos y * (-Real.sin y))) y := by
      have hr : HasDerivAt (fun x : ℝ ↦ x ^ (a - 1 / 2))
          ((a - 1 / 2) * (Real.cos y ^ 2) ^ (a - 1 / 2 - 1)) (Real.cos y ^ 2) :=
        Real.hasDerivAt_rpow_const (Or.inl hcos_sq.ne')
      simpa only [Function.comp_def, show a - 1 / 2 - 1 = a - 3 / 2 by ring] using
        hr.comp y hcos_sq_d
    have hH := h1.mul ((hpow1.const_mul s).add
      ((hpow2.const_mul (2 * a)).mul (Real.hasDerivAt_sin y)))
    refine hH.congr_deriv ?_
    have hcos_half : Real.cos y = (Real.cos y ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hcos.le]
    have hhalf_eq : (Real.cos y ^ 2) ^ (a - 1 / 2) = (Real.cos y ^ 2) ^ (a - 1) * Real.cos y := by
      conv_rhs => rhs; rw [hcos_half]
      rw [← Real.rpow_add hcos_sq]; ring_nf
    have h32_eq : (Real.cos y ^ 2) ^ (a - 3 / 2) * Real.cos y = (Real.cos y ^ 2) ^ (a - 1) := by
      conv_lhs => rhs; rw [hcos_half]
      rw [← Real.rpow_add hcos_sq]; ring_nf
    have ha_eq : (Real.cos y ^ 2) ^ a = (Real.cos y ^ 2) ^ (a - 1) * Real.cos y ^ 2 := by
      rw [← Real.rpow_add_one hcos_sq.ne']; congr 1; ring
    have hsin2 : Real.sin y ^ 2 = 1 - Real.cos y ^ 2 := Real.sin_sq y
    dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [hhalf_eq]
    calc
      s * Real.exp (s * y) *
          (s * (Real.cos y ^ 2) ^ a +
            2 * a * ((Real.cos y ^ 2) ^ (a - 1) * Real.cos y) * Real.sin y) +
          Real.exp (s * y) *
            (s * (a * (Real.cos y ^ 2) ^ (a - 1) * (2 * Real.cos y * -Real.sin y)) +
              (2 * a * ((a - 1 / 2) * (Real.cos y ^ 2) ^ (a - 3 / 2) *
                (2 * Real.cos y * -Real.sin y)) * Real.sin y +
                2 * a * ((Real.cos y ^ 2) ^ (a - 1) * Real.cos y) * Real.cos y))
        = Real.exp (s * y) *
            (s ^ 2 * (Real.cos y ^ 2) ^ a +
              2 * a * (-2 * a + 1) * ((Real.cos y ^ 2) ^ (a - 3 / 2) * Real.cos y) *
                Real.sin y ^ 2 +
              2 * a * ((Real.cos y ^ 2) ^ (a - 1) * Real.cos y ^ 2)) := by ring
      _ = Real.exp (s * y) *
            (s ^ 2 * (Real.cos y ^ 2) ^ a +
              2 * a * (-2 * a + 1) * (Real.cos y ^ 2) ^ (a - 1) * (1 - Real.cos y ^ 2) +
              2 * a * (Real.cos y ^ 2) ^ a) := by rw [h32_eq, ← ha_eq, hsin2]
      _ = (4 * a ^ 2 + s ^ 2) * (Real.exp (s * y) * (Real.cos y ^ 2) ^ a) -
            2 * a * (2 * a - 1) * (Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1)) := by
          rw [ha_eq]; ring
  have hInt1 : IntervalIntegrable (fun y : ℝ ↦ Real.exp (s * y) * (Real.cos y ^ 2) ^ a) volume
      (-Real.pi / 2) (Real.pi / 2) := by
    simpa only [add_sub_cancel_right] using
      intervalIntegrable_exp_mul_cos_sq_rpow (by linarith : 1 / 2 < a + 1) s
  have hInt2 := intervalIntegrable_exp_mul_cos_sq_rpow ha s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [Real.pi_pos])
    hcont hderiv ((hInt1.const_mul _).sub (hInt2.const_mul _))
  have hH_left : H (-Real.pi / 2) = 0 := by
    have hcos0 : Real.cos (-Real.pi / 2) = 0 := by
      rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    dsimp only [H]; rw [hcos0]; simp [ha0.ne', show a - 2⁻¹ ≠ 0 by linarith]
  have hH_right : H (Real.pi / 2) = 0 := by
    dsimp only [H]; rw [Real.cos_pi_div_two]; simp [ha0.ne', show a - 2⁻¹ ≠ 0 by linarith]
  rw [hH_right, hH_left, sub_zero, intervalIntegral.integral_sub (hInt1.const_mul _)
    (hInt2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  have heq : (4 * a ^ 2 + s ^ 2) * pearsonIVTrigInt (a + 1) s =
      2 * a * (2 * a - 1) * pearsonIVTrigInt a s := by
    dsimp only [pearsonIVTrigInt]; rw [show a + 1 - 1 = a by ring]; linarith
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : 4 * a ^ 2 + s ^ 2 ≠ 0), mul_comm, heq]

private lemma pearsonIVConst_inv_add_one {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    (pearsonIVConst (a + 1) s)⁻¹ =
      2 * a * (2 * a - 1) / (4 * a ^ 2 + s ^ 2) * (pearsonIVConst a s)⁻¹ := by
  have ha1 : 1 / 2 < a + 1 := by linarith
  rw [pearsonIVConst_of_gt ha1, pearsonIVConst_of_gt ha, inv_div, inv_div]
  have h4 : (4 : ℝ) ^ (a + 1 - 1) = 4 * 4 ^ (a - 1) := by
    rw [show a + 1 - 1 = (a - 1) + 1 by ring, Real.rpow_add_one (by norm_num)]; ring
  have hG2a : Real.Gamma (2 * (a + 1) - 1) = 2 * a * (2 * a - 1) * Real.Gamma (2 * a - 1) := by
    rw [show 2 * (a + 1) - 1 = 2 * a + 1 by ring, Real.Gamma_add_one (by linarith),
      show 2 * a = (2 * a - 1) + 1 by ring, Real.Gamma_add_one (by linarith)]; ring
  set z : ℂ := (a : ℂ) - (s / 2 : ℝ) * Complex.I
  have hz_ne : z ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [z, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, sub_zero, zero_re] at this
    linarith
  have hGz : Complex.Gamma (((a + 1 : ℝ) : ℂ) - (s / 2 : ℝ) * Complex.I) =
      z * Complex.Gamma z := by
    rw [show ((a + 1 : ℝ) : ℂ) - (s / 2 : ℝ) * Complex.I = z + 1 by simp [z]; ring,
      Complex.Gamma_add_one z hz_ne]
  have hznorm : ‖z‖ ^ 2 = (4 * a ^ 2 + s ^ 2) / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, sub_zero, sub_im, mul_im, add_zero, zero_sub]
    ring
  have hGnorm : ‖Complex.Gamma (((a + 1 : ℝ) : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 =
      (4 * a ^ 2 + s ^ 2) / 4 * ‖Complex.Gamma z‖ ^ 2 := by
    rw [hGz, norm_mul, mul_pow, hznorm]
  have h4pos : (4 : ℝ) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hGzn : ‖Complex.Gamma z‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (complex_gamma_sub_im_ne_zero (by linarith) (s / 2)))
  have hden : 4 * a ^ 2 + s ^ 2 ≠ 0 := by positivity
  rw [h4, hG2a, show (↑(a + 1) : ℂ) = ((a + 1 : ℝ) : ℂ) by rfl]
  rw [hGnorm]
  field_simp [h4pos, hGzn, hden]

private lemma pearsonIVTrigInt_pos {a : ℝ} (ha : 1 / 2 < a) : 0 < pearsonIVTrigInt a 0 := by
  rw [pearsonIVTrigInt_zero ha]
  exact inv_pos.mpr (pearsonIVConst_pos ha 0)

private lemma pearsonIVTrigInt_ratio_natCast {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) (n : ℕ) :
    pearsonIVTrigInt (a + n) s / (pearsonIVConst (a + n) s)⁻¹ =
      pearsonIVTrigInt a s / (pearsonIVConst a s)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have han : 1 / 2 < a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hc_ne : 2 * (a + n) * (2 * (a + n) - 1) / (4 * (a + n) ^ 2 + s ^ 2) ≠ 0 := by
      have h1 : 0 < a + (n : ℝ) := by linarith
      have h2 : 0 < 2 * (a + (n : ℝ)) - 1 := by linarith
      positivity
    rw [Nat.cast_succ, ← add_assoc, pearsonIVTrigInt_add_one han s,
      pearsonIVConst_inv_add_one han s, mul_div_mul_left _ _ hc_ne, ih]

private lemma cos_sq_rpow_add_natCast {a : ℝ} (ha : 1 / 2 < a) (n : ℕ) (y : ℝ) :
    (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1) =
      (Real.cos y ^ 2) ^ n * (Real.cos y ^ 2) ^ (a - 1) := by
  rcases eq_or_lt_of_le (sq_nonneg (Real.cos y)) with h0 | hpos
  · rw [← h0]
    cases n with
    | zero => simp
    | succ n =>
      rw [Real.zero_rpow (by push_cast; linarith), zero_pow (Nat.succ_ne_zero n), zero_mul]
  · rw [show a + (n : ℝ) - 1 = (n : ℝ) + (a - 1) by ring, Real.rpow_add hpos, Real.rpow_natCast]

private lemma tendsto_pearsonIVTrigInt_div_zero {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ pearsonIVTrigInt (a + n) s / pearsonIVTrigInt (a + n) 0) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : ContinuousAt (fun y : ℝ ↦ Real.exp (s * y)) 0) (ε / 2) (half_pos hε)
  set δ : ℝ := min (r / 2) (Real.pi / 4)
  have hδpos : 0 < δ := lt_min (half_pos hr) (by positivity [Real.pi_pos])
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδ_lt_pi2 : δ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hδ2_pos : 0 < δ / 2 := half_pos hδpos
  have hδ2_lt : δ / 2 < δ := half_lt_self hδpos
  have hcos_d2_pos : 0 < Real.cos (δ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ2_lt.trans hδ_lt_pi2⟩
  have hcos_lt : Real.cos δ < Real.cos (δ / 2) :=
    Real.strictAntiOn_cos ⟨hδ2_pos.le, by linarith [Real.pi_pos]⟩
      ⟨hδpos.le, by linarith [Real.pi_pos]⟩ hδ2_lt
  set q : ℝ := Real.cos δ ^ 2 / Real.cos (δ / 2) ^ 2
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one (pow_pos hcos_d2_pos 2)).mpr <| pow_lt_pow_left₀ hcos_lt
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδ_lt_pi2.le⟩) two_ne_zero
  set c₀ : ℝ := min 1 ((Real.cos (δ / 2) ^ 2) ^ (a - 1))
  have hc₀_pos : 0 < c₀ := lt_min one_pos (Real.rpow_pos_of_pos (pow_pos hcos_d2_pos 2) _)
  set M : ℝ := Real.exp (|s| * (Real.pi / 2)) + 1
  have hM0 : 0 ≤ M := by positivity
  set K : ℝ := M * pearsonIVTrigInt a 0 / (δ * c₀)
  have hlim : Tendsto (fun n : ℕ ↦ K * q ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul K
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have han : 1 / 2 < a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hI0_pos : 0 < pearsonIVTrigInt (a + n) 0 := pearsonIVTrigInt_pos han
  have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hint_ns := intervalIntegrable_exp_mul_cos_sq_rpow han s
  have hint_n0 := intervalIntegrable_exp_mul_cos_sq_rpow han 0
  have hint_a0 := intervalIntegrable_exp_mul_cos_sq_rpow ha 0
  have hlow_int : δ * c₀ * (Real.cos (δ / 2) ^ 2) ^ n ≤ pearsonIVTrigInt (a + n) 0 := by
    have hint_n0' : IntervalIntegrable (fun y : ℝ ↦ (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1))
        volume (-Real.pi / 2) (Real.pi / 2) := by
      simpa only [zero_mul, Real.exp_zero, one_mul] using hint_n0
    have hint_sub : IntervalIntegrable (fun y : ℝ ↦ (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1))
        volume (-δ / 2) (δ / 2) :=
      hint_n0'.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hle]; constructor <;> linarith)
        (by rw [uIcc_of_le hle]; constructor <;> linarith))
    have hce : ∫ _ in (-δ / 2)..(δ / 2), c₀ * (Real.cos (δ / 2) ^ 2) ^ n =
        δ * c₀ * (Real.cos (δ / 2) ^ 2) ^ n := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hmono1 : δ * c₀ * (Real.cos (δ / 2) ^ 2) ^ n ≤
        ∫ y in (-δ / 2)..(δ / 2), (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1) := by
      rw [← hce]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        hint_sub fun y hy ↦ ?_
      have hy_abs : |y| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hcos_y_ge : Real.cos (δ / 2) ≤ Real.cos y := by
        rw [← Real.cos_abs y]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg y, by linarith [Real.pi_pos, hδ2_lt.trans hδ_lt_pi2]⟩
          ⟨hδ2_pos.le, by linarith [Real.pi_pos, hδ2_lt.trans hδ_lt_pi2]⟩ hy_abs
      have hsq_ge : Real.cos (δ / 2) ^ 2 ≤ Real.cos y ^ 2 :=
        pow_le_pow_left₀ hcos_d2_pos.le hcos_y_ge 2
      have hsq_pos : 0 < Real.cos y ^ 2 := lt_of_lt_of_le (pow_pos hcos_d2_pos 2) hsq_ge
      have hc0_le : c₀ ≤ (Real.cos y ^ 2) ^ (a - 1) := by
        rcases le_total 0 (a - 1) with ha1 | ha1
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow (pow_pos hcos_d2_pos 2).le hsq_ge ha1)
        · exact (min_le_left _ _).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
            hsq_pos (Real.cos_sq_le_one y) ha1)
      rw [cos_sq_rpow_add_natCast ha n y, mul_comm c₀]
      exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg hcos_d2_pos.le 2) hsq_ge n) hc0_le hc₀_pos.le
        (pow_nonneg (sq_nonneg _) n)
    have hmono2 : ∫ y in (-δ / 2)..(δ / 2), (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1) ≤
        pearsonIVTrigInt (a + n) 0 := by
      simp only [pearsonIVTrigInt, zero_mul, Real.exp_zero, one_mul]
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hle]
      exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint_n0')
        (ae_of_all _ fun y ↦ Real.rpow_nonneg (sq_nonneg _) _)
        (Ioc_subset_Ioc (by linarith) (by linarith)).eventuallySubset
    exact hmono1.trans hmono2
  have hdiff_eq : pearsonIVTrigInt (a + n) s - pearsonIVTrigInt (a + n) 0 =
      ∫ y in (-Real.pi / 2)..(Real.pi / 2),
        (Real.exp (s * y) - 1) * (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1) := by
    simp only [pearsonIVTrigInt, ← intervalIntegral.integral_sub hint_ns hint_n0]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [zero_mul, Real.exp_zero, one_mul]; ring
  have hnorm_bound :
      ‖∫ y in (-Real.pi / 2)..(Real.pi / 2),
          (Real.exp (s * y) - 1) * (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1)‖ ≤
        (ε / 2) * pearsonIVTrigInt (a + n) 0 + M * (Real.cos δ ^ 2) ^ n * pearsonIVTrigInt a 0 := by
    have hint_diff : IntervalIntegrable
        (fun y : ℝ ↦ ‖(Real.exp (s * y) - 1) * (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1)‖)
        volume (-Real.pi / 2) (Real.pi / 2) :=
      (hint_ns.sub hint_n0).norm.congr fun y _ ↦ by
        simp only [zero_mul, Real.exp_zero, one_mul]; ring_nf
    have h1 : IntervalIntegrable (fun y : ℝ ↦ (ε / 2) * (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1))
        volume (-Real.pi / 2) (Real.pi / 2) := by
      simpa only [zero_mul, Real.exp_zero, one_mul] using hint_n0.const_mul (ε / 2)
    have h2 : IntervalIntegrable
        (fun y : ℝ ↦ M * (Real.cos δ ^ 2) ^ n * (Real.cos y ^ 2) ^ (a - 1))
        volume (-Real.pi / 2) (Real.pi / 2) := by
      simpa only [zero_mul, Real.exp_zero,
        one_mul] using hint_a0.const_mul (M * (Real.cos δ ^ 2) ^ n)
    have hmono : ∫ y in (-Real.pi / 2)..(Real.pi / 2),
        ‖(Real.exp (s * y) - 1) * (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1)‖ ≤
        ∫ y in (-Real.pi / 2)..(Real.pi / 2),
          ((ε / 2) * (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1) +
            M * (Real.cos δ ^ 2) ^ n * (Real.cos y ^ 2) ^ (a - 1)) := by
      refine intervalIntegral.integral_mono_on hle hint_diff (h1.add h2) fun y hy ↦ ?_
      have hwn : 0 ≤ (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1) := Real.rpow_nonneg (sq_nonneg _) _
      have hw0 : 0 ≤ (Real.cos y ^ 2) ^ (a - 1) := Real.rpow_nonneg (sq_nonneg _) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwn]
      rcases le_or_gt |y| δ with hy_le | hy_gt
      · have hlt := hball (by rw [Real.dist_eq, sub_zero]; exact hy_le.trans_lt hδ_lt_r)
        rw [Real.dist_eq, mul_zero, Real.exp_zero] at hlt
        have ht2 : 0 ≤ M * (Real.cos δ ^ 2) ^ n * (Real.cos y ^ 2) ^ (a - 1) := by positivity
        linarith [mul_le_mul_of_nonneg_right hlt.le hwn]
      · have hy_abs_le : |y| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hcos_le : Real.cos y ≤ Real.cos δ := by
          rw [← Real.cos_abs y]
          exact Real.strictAntiOn_cos.antitoneOn ⟨hδpos.le, by linarith [Real.pi_pos]⟩
            ⟨abs_nonneg y, by linarith [Real.pi_pos]⟩ hy_gt.le
        have hcos_y_nn : 0 ≤ Real.cos y := by
          rw [← Real.cos_abs y]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg y, Real.pi_pos], hy_abs_le⟩
        have hpow_le : (Real.cos y ^ 2) ^ n ≤ (Real.cos δ ^ 2) ^ n :=
          pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hcos_y_nn hcos_le 2) n
        have hexp_le : |Real.exp (s * y) - 1| ≤ M := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_pos (Real.exp_pos _), abs_one]
          have hs_le : s * y ≤ |s| * (Real.pi / 2) := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hy_abs_le (abs_nonneg _)
          linarith [Real.exp_le_exp.mpr hs_le]
        have hterm2 : |Real.exp (s * y) - 1| * (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1) ≤
            M * (Real.cos δ ^ 2) ^ n * (Real.cos y ^ 2) ^ (a - 1) := by
          rw [cos_sq_rpow_add_natCast ha n y, mul_assoc]
          exact mul_le_mul hexp_le (mul_le_mul_of_nonneg_right hpow_le hw0)
            (mul_nonneg (pow_nonneg (sq_nonneg _) _) hw0) hM0
        linarith [mul_nonneg (half_pos hε).le hwn]
    have hsplit : ∫ y in (-Real.pi / 2)..(Real.pi / 2),
        ((ε / 2) * (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1) +
          M * (Real.cos δ ^ 2) ^ n * (Real.cos y ^ 2) ^ (a - 1)) =
        (ε / 2) * pearsonIVTrigInt (a + n) 0 + M * (Real.cos δ ^ 2) ^ n * pearsonIVTrigInt a 0 := by
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      simp [pearsonIVTrigInt]
    exact (intervalIntegral.norm_integral_le_integral_norm hle).trans (hmono.trans_eq hsplit)
  have hdist_le :
      dist (pearsonIVTrigInt (a + n) s / pearsonIVTrigInt (a + n) 0) 1 ≤ ε / 2 + K * q ^ n := by
    rw [Real.dist_eq, div_sub_one hI0_pos.ne', abs_div, abs_of_pos hI0_pos, hdiff_eq,
      ← Real.norm_eq_abs, div_le_iff₀ hI0_pos]
    calc
      ‖∫ y in (-Real.pi / 2)..(Real.pi / 2),
          (Real.exp (s * y) - 1) * (Real.cos y ^ 2) ^ (a + (n : ℝ) - 1)‖
        ≤ (ε / 2) * pearsonIVTrigInt (a + n) 0 +
            M * (Real.cos δ ^ 2) ^ n * pearsonIVTrigInt a 0 := hnorm_bound
      _ = (ε / 2) * pearsonIVTrigInt (a + n) 0 +
            (K * q ^ n) * (δ * c₀ * (Real.cos (δ / 2) ^ 2) ^ n) := by
          simp only [K, q, div_pow]
          field_simp [hδpos.ne', hc₀_pos.ne', pow_ne_zero 2 hcos_d2_pos.ne']
      _ ≤ (ε / 2) * pearsonIVTrigInt (a + n) 0 + (K * q ^ n) * pearsonIVTrigInt (a + n) 0 := by
          gcongr; exact mul_nonneg (by positivity [pearsonIVTrigInt_pos ha]) (pow_nonneg hq0 _)
      _ = (ε / 2 + K * q ^ n) * pearsonIVTrigInt (a + n) 0 := by ring
  have hN_n := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity [pearsonIVTrigInt_pos ha])
    (pow_nonneg hq0 _))] at hN_n
  linarith

private lemma arg_eq_arctan_div {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hlt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg, Real.arctan_tan hlt.1 hlt.2]

private lemma tendsto_pearsonIVConst_zero_div {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (pearsonIVConst (a + n) 0)⁻¹ / (pearsonIVConst (a + n) s)⁻¹)
      atTop (𝓝 1) := by
  set y : ℝ := s / 2
  have hrew : ∀ n : ℕ,
      (pearsonIVConst (a + n) 0)⁻¹ / (pearsonIVConst (a + n) s)⁻¹ =
        (‖Complex.Gamma (((a + n : ℝ) : ℂ) - (y : ℂ) * Complex.I)‖ /
          Real.Gamma (a + n)) ^ 2 := fun n ↦ by
    have han : 1 / 2 < a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [pearsonIVConst_of_gt han, pearsonIVConst_of_gt han, inv_div, inv_div]
    have hGn_norm : ‖Complex.Gamma (((a + n : ℝ) : ℂ) - ((0 / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        Real.Gamma (a + n) ^ 2 := by
      simp only [zero_div, ofReal_zero, zero_mul, sub_zero, Complex.Gamma_ofReal, Complex.norm_real]
      rw [Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos (by linarith))]
    rw [hGn_norm, show ((s / 2 : ℝ) : ℂ) = (y : ℂ) from rfl]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * (a + (n : ℝ)) - 1)).ne',
      Real.pi_ne_zero, (Real.Gamma_pos_of_pos (by linarith : 0 < a + n)).ne']
  simp_rw [hrew]
  suffices hlim : Tendsto
      (fun n : ℕ ↦
        ‖Complex.Gamma (((a + n : ℝ) : ℂ) - (y : ℂ) * Complex.I)‖ / Real.Gamma (a + n))
      atTop (𝓝 1) by
    simpa only [one_pow] using hlim.pow 2
  have hexp_form : ∀ n : ℕ,
      ‖Complex.Gamma (((a + n : ℝ) : ℂ) - (y : ℂ) * Complex.I)‖ / Real.Gamma (a + n) =
        Real.exp ((TauCeti.logGamma (((a + n : ℝ) : ℂ) - (y : ℂ) * Complex.I)).re -
          (TauCeti.logGamma ((a + n : ℝ) : ℂ)).re) := fun n ↦ by
    set x : ℝ := a + n
    have hx : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    set z : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
    have hGz : ‖Complex.Gamma z‖ = Real.exp (TauCeti.logGamma z).re := by
      rw [← TauCeti.exp_logGamma (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [z, hx]))),
        Complex.norm_exp]
    have hGx : Real.Gamma x = Real.exp (TauCeti.logGamma (x : ℂ)).re := by
      have h1 : ‖Complex.Gamma (x : ℂ)‖ = Real.exp (TauCeti.logGamma (x : ℂ)).re := by
        rw [← TauCeti.exp_logGamma (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hx]))),
          Complex.norm_exp]
      simpa only [Complex.Gamma_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos hx).le] using h1
    rw [hGz, hGx, Real.exp_sub]
  simp_rw [hexp_form]
  suffices hdiff : Tendsto (fun n : ℕ ↦
      (TauCeti.logGamma (((a + n : ℝ) : ℂ) - (y : ℂ) * Complex.I)).re -
        (TauCeti.logGamma ((a + n : ℝ) : ℂ)).re) atTop (𝓝 0) by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hdiff
  have hinv_tend : Tendsto (fun n : ℕ ↦ (a + (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop)
  have h1_tend : Tendsto (fun n : ℕ ↦
      ((a + (n : ℝ) - 1 / 2) / 2) * Real.log (1 + (y / (a + (n : ℝ))) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa only [mul_zero] using hinv_tend.const_mul (y ^ 2 / 2))
    set x : ℝ := a + n
    have hx : 1 / 2 < x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hx0 : 0 < x := by linarith
    have hlog0 : 0 ≤ Real.log (1 + (y / x) ^ 2) := Real.log_nonneg (by linarith [sq_nonneg (y / x)])
    have hlog_le : Real.log (1 + (y / x) ^ 2) ≤ (y / x) ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (y / x) ^ 2 by positivity)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hlog0)]
    exact (mul_le_mul (show (x - 1 / 2) / 2 ≤ x / 2 by linarith) hlog_le hlog0
      (by positivity)).trans_eq (by field_simp [hx0.ne'])
  have h2_tend : Tendsto (fun n : ℕ ↦ y * Real.arctan (y / (a + (n : ℝ)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa only [mul_zero] using hinv_tend.const_mul (y ^ 2))
    set x : ℝ := a + n
    have hx0 : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |y| * |Real.arctan (y / x)| ≤ |y| * |y / x| :=
        mul_le_mul_of_nonneg_left Real.abs_arctan_le_abs (abs_nonneg _)
      _ = y ^ 2 * x⁻¹ := by rw [div_eq_mul_inv, abs_mul, abs_inv, abs_of_pos hx0, ← mul_assoc,
        ← sq, sq_abs]
  have h3_tend : Tendsto (fun n : ℕ ↦
      ((12 * (((a + n : ℝ) : ℂ) - (y : ℂ) * Complex.I))⁻¹).re -
        ((12 * ((a + n : ℝ) : ℂ))⁻¹).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa only [mul_zero] using hinv_tend.const_mul (1 / 6 : ℝ))
    set x : ℝ := a + n
    have hx0 : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    set z : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
    have hnz : ‖(12 * z)⁻¹‖ ≤ (12 * x)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
        ((by simp [z] : z.re = x) ▸ Complex.re_le_norm z) (by norm_num))
    have hnx : ‖(12 * (x : ℂ))⁻¹‖ ≤ (12 * x)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    calc
      ‖((12 * z)⁻¹).re - ((12 * (x : ℂ))⁻¹).re‖
        ≤ ‖(12 * z)⁻¹‖ + ‖(12 * (x : ℂ))⁻¹‖ :=
          (norm_sub_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))
      _ ≤ (12 * x)⁻¹ + (12 * x)⁻¹ := add_le_add hnz hnx
      _ = (1 / 6 : ℝ) * x⁻¹ := by ring
  have h4_tend : Tendsto (fun n : ℕ ↦
      (Complex.stirlingRemainder₂ (((a + n : ℝ) : ℂ) - (y : ℂ) * Complex.I)).re -
        (Complex.stirlingRemainder₂ ((a + n : ℝ) : ℂ)).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa only [zero_pow (by norm_num : 3 ≠ 0), mul_zero] using
        (hinv_tend.pow 3).const_mul (Real.pi / 128))
    set x : ℝ := a + n
    have hx0 : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    set z : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
    have hrz : ‖Complex.stirlingRemainder₂ z‖ ≤ Real.pi / (256 * x ^ 3) :=
      (Complex.norm_stirlingRemainder₂_le (by simp [z, hx0])).trans (div_le_div_of_nonneg_left
        Real.pi_pos.le (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hx0.le ((by simp [z] : z.re = x) ▸ Complex.re_le_norm z) 3)
          (by norm_num)))
    have hrx : ‖Complex.stirlingRemainder₂ (x : ℂ)‖ ≤ Real.pi / (256 * x ^ 3) := by
      refine (Complex.norm_stirlingRemainder₂_le (by simp [hx0])).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    calc
      ‖(Complex.stirlingRemainder₂ z).re - (Complex.stirlingRemainder₂ (x : ℂ)).re‖
        ≤ ‖Complex.stirlingRemainder₂ z‖ + ‖Complex.stirlingRemainder₂ (x : ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))
      _ ≤ Real.pi / (256 * x ^ 3) + Real.pi / (256 * x ^ 3) := add_le_add hrz hrx
      _ = (Real.pi / 128) * (x⁻¹) ^ 3 := by ring
  have hsum_tend := (((h1_tend.sub h2_tend).add h3_tend).add h4_tend)
  simp only [sub_zero, add_zero] at hsum_tend
  refine hsum_tend.congr fun n ↦ ?_
  set x : ℝ := a + n
  have hx0 : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  set z : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
  have hz_norm : ‖z‖ = x * Real.sqrt (1 + (y / x) ^ 2) := by
    have hsq : ‖z‖ ^ 2 = (x * Real.sqrt (1 + (y / x) ^ 2)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
      simp only [z, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, sub_zero, sub_im, mul_im, add_zero, zero_sub]
      field_simp [hx0.ne']
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hlogz_re : (Complex.log z).re = Real.log x + Real.log (1 + (y / x) ^ 2) / 2 := by
    rw [Complex.log_re, hz_norm,
      Real.log_mul hx0.ne' (Real.sqrt_pos.mpr (by positivity)).ne', Real.log_sqrt (by positivity)]
  have hlogz_im : (Complex.log z).im = -Real.arctan (y / x) := by
    rw [Complex.log_im, arg_eq_arctan_div (by simp [z, hx0])]
    simp [z, neg_div, Real.arctan_neg]
  have heqz := congrArg Complex.re (Complex.stirlingRemainder₂_def z)
  have heqx := congrArg Complex.re (Complex.stirlingRemainder₂_def (x : ℂ))
  have hprodz : ((z - 1 / 2) * Complex.log z).re =
      (x - 1 / 2) * (Real.log x + Real.log (1 + (y / x) ^ 2) / 2) - y * Real.arctan (y / x) := by
    simp [z, Complex.mul_re, hlogz_re, hlogz_im]
  have hprodx : (((x : ℂ) - 1 / 2) * Complex.log (x : ℂ)).re = (x - 1 / 2) * Real.log x := by
    have h1 : (Complex.log (x : ℂ)).re = Real.log x := by
      rw [Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have h2 : (Complex.log (x : ℂ)).im = 0 := by
      rw [Complex.log_im, Complex.arg_ofReal_of_nonneg hx0.le]
    simp [Complex.mul_re, h1, h2]
  simp only [sub_re, add_re, Complex.ofReal_re] at heqz heqx
  rw [hprodz, show z.re = x by simp [z]] at heqz
  rw [hprodx] at heqx
  linarith

/-- Exact trigonometric normalization integral for the Pearson Type IV kernel. -/
theorem integral_exp_mul_cos_sq_rpow {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    ∫ y in (-Real.pi / 2)..(Real.pi / 2), Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1) =
      (pearsonIVConst a s)⁻¹ := by
  change pearsonIVTrigInt a s = (pearsonIVConst a s)⁻¹
  have hprod : Tendsto
      (fun n : ℕ ↦
        (pearsonIVTrigInt (a + n) s / pearsonIVTrigInt (a + n) 0) *
          ((pearsonIVConst (a + n) 0)⁻¹ / (pearsonIVConst (a + n) s)⁻¹))
      atTop (𝓝 (1 * 1)) :=
    (tendsto_pearsonIVTrigInt_div_zero ha s).mul (tendsto_pearsonIVConst_zero_div ha s)
  rw [mul_one] at hprod
  have hconst_seq : ∀ n : ℕ,
      (pearsonIVTrigInt (a + n) s / pearsonIVTrigInt (a + n) 0) *
        ((pearsonIVConst (a + n) 0)⁻¹ / (pearsonIVConst (a + n) s)⁻¹) =
        pearsonIVTrigInt a s / (pearsonIVConst a s)⁻¹ := fun n ↦ by
    have han : 1 / 2 < a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hR0 : pearsonIVConst (a + n) 0 ≠ 0 := (pearsonIVConst_pos han 0).ne'
    have hRs : pearsonIVConst (a + n) s ≠ 0 := (pearsonIVConst_pos han s).ne'
    calc
      (pearsonIVTrigInt (a + n) s / pearsonIVTrigInt (a + n) 0) *
          ((pearsonIVConst (a + n) 0)⁻¹ / (pearsonIVConst (a + n) s)⁻¹)
        = (pearsonIVTrigInt (a + n) s / (pearsonIVConst (a + n) 0)⁻¹) *
            ((pearsonIVConst (a + n) 0)⁻¹ / (pearsonIVConst (a + n) s)⁻¹) := by
          rw [pearsonIVTrigInt_zero han]
      _ = pearsonIVTrigInt (a + n) s / (pearsonIVConst (a + n) s)⁻¹ := by
          field_simp [hR0, hRs]
      _ = pearsonIVTrigInt a s / (pearsonIVConst a s)⁻¹ := pearsonIVTrigInt_ratio_natCast ha s n
  have h1 : pearsonIVTrigInt a s / (pearsonIVConst a s)⁻¹ = 1 :=
    tendsto_nhds_unique tendsto_const_nhds (hprod.congr hconst_seq)
  exact (div_eq_one_iff_eq (inv_pos.mpr (pearsonIVConst_pos ha s)).ne').mp h1

private lemma image_tan_Ioo :
    Real.tan '' Ioo (-Real.pi / 2) (Real.pi / 2) = univ := by
  ext x
  simp only [mem_image, mem_Ioo, mem_univ, iff_true]
  refine ⟨Real.arctan x, ⟨?_, Real.arctan_lt_pi_div_two x⟩, Real.tan_arctan x⟩
  rw [show -Real.pi / 2 = -(Real.pi / 2) by ring]
  exact Real.neg_pi_div_two_lt_arctan x

/-- For `1 / 2 < a`, the Pearson Type IV real density integrates to `1` over `ℝ`. -/
theorem integral_pearsonIVPDFReal {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    ∫ x, pearsonIVPDFReal a s x = 1 := by
  have hcongr : ∫ x, pearsonIVPDFReal a s x =
      pearsonIVConst a s * ∫ x, Real.exp (s * Real.arctan x) / (1 + x ^ 2) ^ a := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [pearsonIVPDFReal_of_gt ha, mul_div_assoc]
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioo (-Real.pi / 2) (Real.pi / 2))
    measurableSet_Ioo
    (fun y hy ↦ (Real.hasDerivAt_tan_of_mem_Ioo (by simpa [neg_div] using hy)).hasDerivWithinAt)
    (Real.strictMonoOn_tan.injOn.mono (fun y hy ↦ by simpa [neg_div] using hy))
    (fun x : ℝ ↦ Real.exp (s * Real.arctan x) / (1 + x ^ 2) ^ a)
  rw [image_tan_Ioo, setIntegral_univ] at hsub
  have htrig : (∫ y in Ioo (-Real.pi / 2) (Real.pi / 2),
      |1 / Real.cos y ^ 2| •
        (Real.exp (s * Real.arctan (Real.tan y)) / (1 + Real.tan y ^ 2) ^ a)) =
      ∫ y in (-Real.pi / 2)..(Real.pi / 2), Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1) := by
    have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy' : y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by simpa [neg_div] using hy
    have hcos_sq : 0 < Real.cos y ^ 2 := pow_pos (Real.cos_pos_of_mem_Ioo hy') 2
    have htan : 1 + Real.tan y ^ 2 = (Real.cos y ^ 2)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div hcos_sq.ne', Real.cos_sq_add_sin_sq,
        inv_eq_one_div]
    rw [smul_eq_mul, abs_of_pos (by positivity), Real.arctan_tan hy'.1 hy'.2, htan,
      Real.inv_rpow hcos_sq.le, one_div, div_inv_eq_mul,
      show (Real.cos y ^ 2)⁻¹ = (Real.cos y ^ 2) ^ (-1 : ℝ) from
        (Real.rpow_neg_one (Real.cos y ^ 2)).symm]
    calc
      (Real.cos y ^ 2) ^ (-1 : ℝ) * (Real.exp (s * y) * (Real.cos y ^ 2) ^ a)
        = Real.exp (s * y) * ((Real.cos y ^ 2) ^ (-1 : ℝ) * (Real.cos y ^ 2) ^ a) := by ring
      _ = Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1) := by
        rw [← Real.rpow_add hcos_sq]; ring_nf
  rw [hcongr, hsub, htrig, integral_exp_mul_cos_sq_rpow ha s,
    mul_inv_cancel₀ (pearsonIVConst_pos ha s).ne']

private lemma lintegral_pearsonIVPDF_eq_one {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    ∫⁻ x, pearsonIVPDF a s x = 1 := by
  simp_rw [pearsonIVPDF_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pearsonIVPDFReal a s)
    (ae_of_all _ (pearsonIVPDFReal_nonneg a s)), integral_pearsonIVPDFReal ha s, ENNReal.ofReal_one]

/-- For `1 / 2 < a`, `pearsonIVMeasure a s` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_pearsonIVMeasure {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    IsProbabilityMeasure (pearsonIVMeasure a s) := by
  constructor
  rw [pearsonIVMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_pearsonIVPDF_eq_one ha s]

/-- `pearsonIVMeasure a s` is a finite measure for every `(a, s)`, including the degenerate
zero-measure branch `a ≤ 1 / 2`. -/
instance isFiniteMeasure_pearsonIVMeasure (a s : ℝ) :
    IsFiniteMeasure (pearsonIVMeasure a s) := by
  rcases lt_or_ge (1 / 2) a with ha | ha
  · have : IsProbabilityMeasure (pearsonIVMeasure a s) :=
      isProbabilityMeasure_pearsonIVMeasure ha s
    infer_instance
  · have hzero : pearsonIVMeasure a s = 0 := by
      have hpdf : pearsonIVPDF a s = 0 := by
        funext x
        simp [pearsonIVPDF_apply, pearsonIVPDFReal_of_le ha]
      rw [pearsonIVMeasure_def, hpdf, withDensity_zero]
    rw [hzero]
    infer_instance

/-- Reflecting `pearsonIVMeasure a s` across the origin negates the skewness parameter `s`. -/
theorem pearsonIVMeasure_map_neg (a s : ℝ) :
    (pearsonIVMeasure a s).map Neg.neg = pearsonIVMeasure a (-s) := by
  refine Measure.ext fun t ht ↦ ?_
  have hpre : MeasurableSet (Neg.neg ⁻¹' t) := ht.preimage measurable_neg
  rw [Measure.map_apply measurable_neg ht, pearsonIVMeasure_def, pearsonIVMeasure_def,
    withDensity_apply _ hpre, withDensity_apply _ ht]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (pearsonIVPDF a (-s)) t
  refine (setLIntegral_congr_fun hpre fun x _ ↦ ?_).trans h
  simp only [pearsonIVPDF_neg, neg_neg]

/-- At `s = 0`, the Pearson Type IV measure coincides with the Student-$t$ law with `2 * a - 1`
degrees of freedom rescaled by `1 / √(2 * a - 1)`. -/
theorem pearsonIVMeasure_zero_eq_map_studentTMeasure {a : ℝ} (ha : 1 / 2 < a) :
    (TauCeti.Probability.studentTMeasure (2 * a - 1)).map (fun x ↦ x / Real.sqrt (2 * a - 1)) =
      pearsonIVMeasure a 0 := by
  set ν : ℝ := 2 * a - 1
  have hν : 0 < ν := by simp [ν]; linarith
  have hsqrt : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  set c : ℝ := (Real.sqrt ν)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hsqrt.ne'
  have heq_fn : (fun x : ℝ ↦ x / Real.sqrt ν) = (· * c) := by
    ext x; simp [div_eq_mul_inv, c]
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulRight₀ c hc).toMeasurableEquiv
  have he_coe : (e : ℝ → ℝ) = (fun x ↦ x / Real.sqrt ν) := by
    ext x; simp [e, c, div_eq_mul_inv]
  have he_symm : ∀ y : ℝ, e.symm y = y * Real.sqrt ν := fun y ↦ by
    simp [e, c, Homeomorph.mulRight₀_symm_apply]
  rw [← he_coe, TauCeti.Probability.studentTMeasure_def, e.map_withDensity,
    show (e : ℝ → ℝ) = (· * c) from he_coe.trans heq_fn, Real.map_volume_mul_right hc,
    MeasureTheory.withDensity_smul_measure]
  have hc_inv : |c⁻¹| = Real.sqrt ν := by rw [inv_inv, abs_of_pos hsqrt]
  rw [hc_inv, ← MeasureTheory.withDensity_smul' _ _ ENNReal.ofReal_ne_top, pearsonIVMeasure_def]
  congr 1
  funext y
  rw [Pi.smul_apply, smul_eq_mul, he_symm, TauCeti.Probability.studentTPDF_of_pos hν,
    pearsonIVPDF_apply, pearsonIVPDFReal_of_gt ha, ← ENNReal.ofReal_mul hsqrt.le]
  congr 1
  have hconst : Real.sqrt ν *
      (Real.Gamma ((ν + 1) / 2) * (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))⁻¹) =
      pearsonIVConst a 0 := by
    rw [pearsonIVConst_zero_eq_inv_beta ha, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 / 2 : ℝ) + (a - 1 / 2) = a by ring, show (ν + 1) / 2 = a by dsimp [ν]; ring,
      show ν / 2 = a - 1 / 2 by dsimp [ν]; ring, Real.sqrt_mul hν.le, inv_div]
    have hGh : Real.Gamma (a - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hsqrt.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hGh]
  have hexp_eq : (1 + (y * Real.sqrt ν) ^ 2 / ν) ^ (-((ν + 1) / 2)) = ((1 + y ^ 2) ^ a)⁻¹ := by
    have hsq : (y * Real.sqrt ν) ^ 2 / ν = y ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hν.le]; field_simp [hν.ne']
    rw [hsq, show (ν + 1) / 2 = a by dsimp [ν]; ring, Real.rpow_neg (by positivity)]
  rw [div_eq_mul_inv, hexp_eq, zero_mul, Real.exp_zero, mul_one, ← mul_assoc, hconst,
    div_eq_mul_inv]

/-! ### 4. Mean and Variance -/

private lemma integrable_pearsonIVPDFReal_of_measure {a s : ℝ} {f : ℝ → ℝ} :
    Integrable f (pearsonIVMeasure a s) ↔ Integrable (fun x ↦ pearsonIVPDFReal a s x * f x) := by
  rw [pearsonIVMeasure_def, show pearsonIVPDF a s = fun x ↦ ENNReal.ofReal (pearsonIVPDFReal a s x)
    from funext (pearsonIVPDF_apply a s)]
  have h := TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff (μ := volume) (g := f)
    (measurable_pearsonIVPDFReal a s).aemeasurable (ae_of_all _ (pearsonIVPDFReal_nonneg a s))
  simpa only [smul_eq_mul] using h

private lemma integral_pearsonIVMeasure_eq {a s : ℝ} (f : ℝ → ℝ) :
    ∫ x, f x ∂pearsonIVMeasure a s = ∫ x, pearsonIVPDFReal a s x * f x := by
  rw [pearsonIVMeasure_def, show pearsonIVPDF a s = fun x ↦ ENNReal.ofReal (pearsonIVPDFReal a s x)
    from funext (pearsonIVPDF_apply a s)]
  simpa only [smul_eq_mul] using
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (measurable_pearsonIVPDFReal a s).aemeasurable
      (ae_of_all _ (pearsonIVPDFReal_nonneg a s)) f

private lemma pearsonIVPDFReal_le_bound {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    pearsonIVPDFReal a s x ≤
      pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) * (1 + x ^ 2) ^ (-a) := by
  rw [pearsonIVPDFReal_of_gt ha, div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤
    1 + x ^ 2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_mul_arctan_le s x) (pearsonIVConst_nonneg a s))
    (Real.rpow_nonneg (by positivity) _)

private lemma abs_le_one_add_sq_half (x : ℝ) : |x| ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])

private lemma one_add_sq_mul_pearsonIVPDFReal_le {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    (1 + x ^ 2) * pearsonIVPDFReal a s x ≤
      pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) * (1 + x ^ 2) ^ (-(a - 1)) := by
  have hpos1 : 0 < 1 + x ^ 2 := by positivity
  calc
    (1 + x ^ 2) * pearsonIVPDFReal a s x
      ≤ (1 + x ^ 2) *
          (pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) * (1 + x ^ 2) ^ (-a)) :=
        mul_le_mul_of_nonneg_left (pearsonIVPDFReal_le_bound ha s x) hpos1.le
    _ = pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) *
          ((1 + x ^ 2) ^ (1 : ℝ) * (1 + x ^ 2) ^ (-a)) := by rw [Real.rpow_one]; ring
    _ = pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) * (1 + x ^ 2) ^ (-(a - 1)) := by
        rw [← Real.rpow_add hpos1]; ring_nf

private lemma integrable_mul_pearsonIVPDFReal {a : ℝ} (ha : 1 < a) (s : ℝ) :
    Integrable (fun x : ℝ ↦ x * pearsonIVPDFReal a s x) := by
  have ha0 : 1 / 2 < a := by linarith
  have hmaj : Integrable (fun x : ℝ ↦
      pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) * (1 + x ^ 2) ^ (-(a - 1 / 2))) :=
    (TauCeti.integrable_one_add_sq_rpow (by linarith : 1 / 2 < a - 1 / 2)).const_mul _
  refine hmaj.mono' ((measurable_id.mul (measurable_pearsonIVPDFReal a s)).aestronglyMeasurable) ?_
  filter_upwards with x
  have hpos1 : 0 < 1 + x ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pearsonIVPDFReal_nonneg a s x)]
  calc
    |x| * pearsonIVPDFReal a s x
      ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) *
          (pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) * (1 + x ^ 2) ^ (-a)) :=
        mul_le_mul (abs_le_one_add_sq_half x) (pearsonIVPDFReal_le_bound ha0 s x)
          (pearsonIVPDFReal_nonneg a s x) (Real.rpow_nonneg hpos1.le _)
    _ = pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) *
          ((1 + x ^ 2) ^ (1 / 2 : ℝ) * (1 + x ^ 2) ^ (-a)) := by ring
    _ = pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) * (1 + x ^ 2) ^ (-(a - 1 / 2)) := by
        rw [← Real.rpow_add hpos1]; ring_nf

private lemma integrable_sq_mul_pearsonIVPDFReal {a : ℝ} (ha : 3 / 2 < a) (s : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ 2 * pearsonIVPDFReal a s x) := by
  have ha0 : 1 / 2 < a := by linarith
  have hmaj : Integrable (fun x : ℝ ↦
      pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) * (1 + x ^ 2) ^ (-(a - 1))) :=
    (TauCeti.integrable_one_add_sq_rpow (by linarith : 1 / 2 < a - 1)).const_mul _
  refine hmaj.mono' (((measurable_id.pow_const 2).mul
    (measurable_pearsonIVPDFReal a s)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x),
    abs_of_nonneg (pearsonIVPDFReal_nonneg a s x)]
  exact (mul_le_mul_of_nonneg_right (by linarith) (pearsonIVPDFReal_nonneg a s x)).trans
    (one_add_sq_mul_pearsonIVPDFReal_le ha0 s x)

private lemma hasDerivAt_pearsonIVPDFReal {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    HasDerivAt (pearsonIVPDFReal a s)
      ((s - 2 * a * x) / (1 + x ^ 2) * pearsonIVPDFReal a s x) x := by
  have hfn : pearsonIVPDFReal a s = fun t ↦
      pearsonIVConst a s * Real.exp (s * Real.arctan t) * (1 + t ^ 2) ^ (-a) := by
    ext t; rw [pearsonIVPDFReal_of_gt ha, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  rw [hfn]
  have hexp : HasDerivAt (fun t ↦ pearsonIVConst a s * Real.exp (s * Real.arctan t))
      (pearsonIVConst a s * (Real.exp (s * Real.arctan x) * (s * (1 + x ^ 2)⁻¹))) x :=
    (((Real.hasDerivAt_arctan' x).const_mul s).exp).const_mul (pearsonIVConst a s)
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (-a)) (-a * (1 + x ^ 2) ^ (-a - 1)) (1 + x ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (by positivity))
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (-a))
      (-a * (1 + x ^ 2) ^ (-a - 1) * (2 * x)) x := by
    simpa only [Function.comp_def] using hrpow.comp x h1
  refine (hexp.mul hpow).congr_deriv ?_
  have hpos1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [show -a - 1 = -a + (-1) by ring, Real.rpow_add hpos1, Real.rpow_neg_one]
  field_simp [hpos1.ne']; ring

private lemma integral_eq_zero_of_hasDerivAt_tendsto_zero {g g' : ℝ → ℝ}
    (hg' : ∀ x, HasDerivAt g (g' x) x) (hint : Integrable g')
    (htop : Tendsto g atTop (𝓝 0)) (hbot : Tendsto g atBot (𝓝 0)) :
    ∫ x : ℝ, g' x = 0 := by
  have hlim := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hzero : ∀ R : ℝ, ∫ x in (-R)..R, g' x = g R - g (-R) := fun R ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg' x) hint.intervalIntegrable
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, g' x) atTop (𝓝 (0 - 0)) :=
    (htop.sub (hbot.comp tendsto_neg_atTop_atBot)).congr (fun R ↦ (hzero R).symm)
  simpa using tendsto_nhds_unique hlim hlim2

private lemma tendsto_one_add_sq_rpow_neg_atTop_and_atBot {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (-r)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (-r)) atBot (𝓝 0) := by
  have htop : Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (-r)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hr).comp
      (tendsto_atTop_add_const_left _ (1 : ℝ) (tendsto_pow_atTop two_ne_zero))
  exact ⟨htop, by simpa only [Function.comp_def, neg_sq] using htop.comp tendsto_neg_atBot_atTop⟩

private lemma integral_id_mul_pearsonIVPDFReal {a : ℝ} (ha : 1 < a) (s : ℝ) :
    ∫ x, x * pearsonIVPDFReal a s x = s / (2 * (a - 1)) := by
  have ha0 : 1 / 2 < a := by linarith
  let g : ℝ → ℝ := fun x ↦ (1 + x ^ 2) * pearsonIVPDFReal a s x
  let g' : ℝ → ℝ := fun x ↦ s * pearsonIVPDFReal a s x - 2 * (a - 1) * (x * pearsonIVPDFReal a s x)
  have hg' : ∀ x, HasDerivAt g (g' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    refine (h1.mul (hasDerivAt_pearsonIVPDFReal ha0 s x)).congr_deriv ?_
    dsimp only [g']; field_simp [(by positivity : (1 + x ^ 2 : ℝ) ≠ 0)]; ring
  have hint1 := (integrable_pearsonIVPDFReal a s).const_mul s
  have hint2 := (integrable_mul_pearsonIVPDFReal ha s).const_mul (2 * (a - 1))
  have hg_bound : ∀ x : ℝ,
      ‖g x‖ ≤ pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) *
        (1 + x ^ 2) ^ (-(a - 1)) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (by positivity) (pearsonIVPDFReal_nonneg a s x))]
    exact one_add_sq_mul_pearsonIVPDFReal_le ha0 s x
  have hlim := tendsto_one_add_sq_rpow_neg_atTop_and_atBot (by linarith : 0 < a - 1)
  have h0 := integral_eq_zero_of_hasDerivAt_tendsto_zero hg' (hint1.sub hint2)
    (squeeze_zero_norm hg_bound (by simpa only [mul_zero] using hlim.1.const_mul _))
    (squeeze_zero_norm hg_bound (by simpa only [mul_zero] using hlim.2.const_mul _))
  dsimp only [g'] at h0
  rw [MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_pearsonIVPDFReal ha0 s, mul_one] at h0
  exact eq_div_of_mul_eq (by linarith) (by linarith)

/-- Mean of the Pearson Type IV distribution for `1 < a`:
`∫ x, x ∂pearsonIVMeasure a s = s / (2 * (a - 1))`. -/
theorem integral_id_pearsonIVMeasure {a : ℝ} (ha : 1 < a) (s : ℝ) :
    ∫ x, x ∂pearsonIVMeasure a s = s / (2 * (a - 1)) := by
  rw [integral_pearsonIVMeasure_eq]
  simpa only [mul_comm] using integral_id_mul_pearsonIVPDFReal ha s

private lemma integral_sq_mul_pearsonIVPDFReal {a : ℝ} (ha : 3 / 2 < a) (s : ℝ) :
    ∫ x, x ^ 2 * pearsonIVPDFReal a s x = (1 + s ^ 2 / (2 * (a - 1))) / (2 * a - 3) := by
  have ha0 : 1 / 2 < a := by linarith
  have ha1 : 1 < a := by linarith
  let g : ℝ → ℝ := fun x ↦ x * (1 + x ^ 2) * pearsonIVPDFReal a s x
  let g' : ℝ → ℝ := fun x ↦
    pearsonIVPDFReal a s x + s * (x * pearsonIVPDFReal a s x) -
      (2 * a - 3) * (x ^ 2 * pearsonIVPDFReal a s x)
  have hg' : ∀ x, HasDerivAt g (g' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 + t ^ 2)) (1 + 3 * x ^ 2) x :=
      ((hasDerivAt_id x).fun_add (hasDerivAt_pow 3 x)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp; ring)
    refine (h1.mul (hasDerivAt_pearsonIVPDFReal ha0 s x)).congr_deriv ?_
    dsimp only [g']; field_simp [(by positivity : (1 + x ^ 2 : ℝ) ≠ 0)]; ring
  have hint1 := integrable_pearsonIVPDFReal a s
  have hint2 := (integrable_mul_pearsonIVPDFReal ha1 s).const_mul s
  have hint12 : Integrable (fun x ↦ pearsonIVPDFReal a s x + s * (x * pearsonIVPDFReal a s x)) :=
    hint1.add hint2
  have hint3 := (integrable_sq_mul_pearsonIVPDFReal ha s).const_mul (2 * a - 3)
  have hg_bound : ∀ x : ℝ,
      ‖g x‖ ≤ pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) *
        (1 + x ^ 2) ^ (-(a - 3 / 2)) := fun x ↦ by
    have hpos1 : 0 < 1 + x ^ 2 := by positivity
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hpos1,
      abs_of_nonneg (pearsonIVPDFReal_nonneg a s x)]
    calc
      |x| * (1 + x ^ 2) * pearsonIVPDFReal a s x
        ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) *
            (pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) * (1 + x ^ 2) ^ (-(a - 1))) := by
          rw [mul_assoc]
          exact mul_le_mul (abs_le_one_add_sq_half x) (one_add_sq_mul_pearsonIVPDFReal_le ha0 s x)
            (mul_nonneg hpos1.le (pearsonIVPDFReal_nonneg a s x)) (Real.rpow_nonneg hpos1.le _)
      _ = pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) *
            ((1 + x ^ 2) ^ (1 / 2 : ℝ) * (1 + x ^ 2) ^ (-(a - 1))) := by ring
      _ = pearsonIVConst a s * Real.exp (|s| * (Real.pi / 2)) * (1 + x ^ 2) ^ (-(a - 3 / 2)) := by
          rw [← Real.rpow_add hpos1]; ring_nf
  have hlim := tendsto_one_add_sq_rpow_neg_atTop_and_atBot (by linarith : 0 < a - 3 / 2)
  have h0 := integral_eq_zero_of_hasDerivAt_tendsto_zero hg' (hint12.sub hint3)
    (squeeze_zero_norm hg_bound (by simpa only [mul_zero] using hlim.1.const_mul _))
    (squeeze_zero_norm hg_bound (by simpa only [mul_zero] using hlim.2.const_mul _))
  dsimp only [g'] at h0
  rw [MeasureTheory.integral_sub hint12 hint3, MeasureTheory.integral_add hint1 hint2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_pearsonIVPDFReal ha0 s, integral_id_mul_pearsonIVPDFReal ha1 s] at h0
  refine eq_div_of_mul_eq (by linarith) ?_
  linarith [show s * (s / (2 * (a - 1))) = s ^ 2 / (2 * (a - 1)) by ring]

/-- Variance of the Pearson Type IV distribution for `3 / 2 < a`:
`Var[id; pearsonIVMeasure a s] = (s ^ 2 + 4 * (a - 1) ^ 2) / (4 * (a - 1) ^ 2 * (2 * a - 3))`. -/
theorem variance_id_pearsonIVMeasure {a : ℝ} (ha : 3 / 2 < a) (s : ℝ) :
    Var[id; pearsonIVMeasure a s] =
      (s ^ 2 + 4 * (a - 1) ^ 2) / (4 * (a - 1) ^ 2 * (2 * a - 3)) := by
  have ha0 : 1 / 2 < a := by linarith
  have ha1 : 1 < a := by linarith
  have : IsProbabilityMeasure (pearsonIVMeasure a s) :=
    isProbabilityMeasure_pearsonIVMeasure ha0 s
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (pearsonIVMeasure a s) :=
    integrable_pearsonIVPDFReal_of_measure.mpr <| by
      simpa only [mul_comm] using integrable_sq_mul_pearsonIVPDFReal ha s
  have hmem : MemLp id 2 (pearsonIVMeasure a s) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hsq_int
  rw [variance_eq_sub hmem]
  have h1 : (pearsonIVMeasure a s)[id] = s / (2 * (a - 1)) :=
    integral_id_pearsonIVMeasure ha1 s
  have h2 : (pearsonIVMeasure a s)[id ^ 2] = (1 + s ^ 2 / (2 * (a - 1))) / (2 * a - 3) := by
    change ∫ x, x ^ 2 ∂pearsonIVMeasure a s = _
    rw [integral_pearsonIVMeasure_eq]
    simpa only [mul_comm] using integral_sq_mul_pearsonIVPDFReal ha s
  rw [h1, h2]
  field_simp [show a - 1 ≠ 0 by linarith, show 2 * a - 3 ≠ 0 by linarith]
  ring

/-! ### 5. Mode, Logarithmic Derivatives, and Log-Concavity / Log-Convexity -/

/-- Exact logarithm of the Pearson Type IV real density when `1 / 2 < a`. -/
theorem log_pearsonIVPDFReal {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    Real.log (pearsonIVPDFReal a s x) =
      Real.log (pearsonIVConst a s) + s * Real.arctan x - a * Real.log (1 + x ^ 2) := by
  rw [pearsonIVPDFReal_of_gt ha]
  have hc : pearsonIVConst a s ≠ 0 := (pearsonIVConst_pos ha s).ne'
  have hexp : Real.exp (s * Real.arctan x) ≠ 0 := (Real.exp_pos _).ne'
  have hpos1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [Real.log_div (mul_ne_zero hc hexp) (Real.rpow_pos_of_pos hpos1 a).ne',
    Real.log_mul hc hexp, Real.log_exp, Real.log_rpow hpos1]

/-- First derivative of `t ↦ Real.log (pearsonIVPDFReal a s t)` for `1 / 2 < a`. -/
theorem hasDerivAt_log_pearsonIVPDFReal {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    HasDerivAt (fun t ↦ Real.log (pearsonIVPDFReal a s t)) ((s - 2 * a * x) / (1 + x ^ 2)) x := by
  have hfn : (fun t ↦ Real.log (pearsonIVPDFReal a s t)) = fun t ↦
      Real.log (pearsonIVConst a s) + s * Real.arctan t - a * Real.log (1 + t ^ 2) :=
    funext (log_pearsonIVPDFReal ha s)
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (pearsonIVConst a s) + s * Real.arctan t)
      (s * (1 + x ^ 2)⁻¹) x := by
    simpa using ((Real.hasDerivAt_arctan' x).const_mul s).const_add (Real.log (pearsonIVConst a s))
  have h2 : HasDerivAt (fun t : ℝ ↦ a * Real.log (1 + t ^ 2)) (a * (2 * x / (1 + x ^ 2))) x := by
    have hd := ((hasDerivAt_pow 2 x).const_add 1).log (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)
    simpa using hd.const_mul a
  refine (h1.sub h2).congr_deriv ?_
  field_simp [(by positivity : (1 + x ^ 2 : ℝ) ≠ 0)]

/-- Second derivative of `t ↦ Real.log (pearsonIVPDFReal a s t)` for `1 / 2 < a`. -/
theorem hasDerivAt_deriv_log_pearsonIVPDFReal {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    HasDerivAt (deriv fun t ↦ Real.log (pearsonIVPDFReal a s t))
      ((2 * a * x ^ 2 - 2 * s * x - 2 * a) / (1 + x ^ 2) ^ 2) x := by
  have hfn : (deriv fun t ↦ Real.log (pearsonIVPDFReal a s t)) =
      fun t ↦ (s - 2 * a * t) / (1 + t ^ 2) :=
    funext fun t ↦ (hasDerivAt_log_pearsonIVPDFReal ha s t).deriv
  rw [hfn]
  have hnum : HasDerivAt (fun t : ℝ ↦ s - 2 * a * t) (-(2 * a)) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * a)).const_sub s
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  refine (hnum.div hden (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)).congr_deriv ?_
  field_simp [(by positivity : (1 + x ^ 2 : ℝ) ≠ 0)]; ring

/-- Strict unimodality: away from the unique mode `s / (2 * a)`, the Pearson Type IV density is
strictly smaller than its value at the mode. -/
theorem pearsonIVPDFReal_lt_mode_of_ne {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {x : ℝ}
    (hx : x ≠ s / (2 * a)) :
    pearsonIVPDFReal a s x < pearsonIVPDFReal a s (s / (2 * a)) := by
  set m : ℝ := s / (2 * a)
  have ha0 : 0 < a := by linarith
  have hcont : Continuous (fun t ↦ Real.log (pearsonIVPDFReal a s t)) :=
    (continuous_pearsonIVPDFReal a s).log fun t ↦ (pearsonIVPDFReal_pos ha s t).ne'
  have hdiff : ∀ t, HasDerivAt (fun u ↦ Real.log (pearsonIVPDFReal a s u))
      ((s - 2 * a * t) / (1 + t ^ 2)) t := hasDerivAt_log_pearsonIVPDFReal ha s
  have hs_eq : s = 2 * a * m := by simp [m]; field_simp [ha0.ne']
  have hlog_lt : Real.log (pearsonIVPDFReal a s x) < Real.log (pearsonIVPDFReal a s m) := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t ↦ Real.log (pearsonIVPDFReal a s t))
        (fun t ↦ (s - 2 * a * t) / (1 + t ^ 2)) hlt hcont.continuousOn fun t _ ↦ hdiff t
      have hc_pos : 0 < (s - 2 * a * c) / (1 + c ^ 2) := by
        rw [hs_eq]; exact div_pos (by nlinarith [hc.2]) (by positivity)
      rw [hslope, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hc_pos
      linarith
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t ↦ Real.log (pearsonIVPDFReal a s t))
        (fun t ↦ (s - 2 * a * t) / (1 + t ^ 2)) hgt hcont.continuousOn fun t _ ↦ hdiff t
      have hc_neg : (s - 2 * a * c) / (1 + c ^ 2) < 0 := by
        rw [hs_eq]; exact div_neg_of_neg_of_pos (by nlinarith [hc.1]) (by positivity)
      rw [hslope, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul] at hc_neg
      linarith
  exact (Real.log_lt_log_iff (pearsonIVPDFReal_pos ha s x) (pearsonIVPDFReal_pos ha s m)).mp hlog_lt

/-- Global mode bound: `pearsonIVPDFReal a s x ≤ pearsonIVPDFReal a s (s / (2 * a))`. -/
theorem pearsonIVPDFReal_le_mode {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    pearsonIVPDFReal a s x ≤ pearsonIVPDFReal a s (s / (2 * a)) := by
  rcases eq_or_ne x (s / (2 * a)) with rfl | hx
  · exact le_rfl
  · exact (pearsonIVPDFReal_lt_mode_of_ne ha s hx).le

private lemma pearsonIV_log_deriv2_eq {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    let m := s / (2 * a)
    let D := Real.sqrt (1 + m ^ 2)
    2 * a * x ^ 2 - 2 * s * x - 2 * a = 2 * a * ((x - m) ^ 2 - D ^ 2) := by
  intro m D
  have hD2 : D ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hs_eq : s = 2 * a * m := by simp [m]; field_simp [(by linarith : a ≠ 0)]
  rw [hD2, hs_eq]; ring

private lemma continuousOn_log_pearsonIVPDFReal {a : ℝ} (ha : 1 / 2 < a) (s : ℝ)
    (S : Set ℝ) : ContinuousOn (fun t ↦ Real.log (pearsonIVPDFReal a s t)) S :=
  ((continuous_pearsonIVPDFReal a s).log fun t ↦ (pearsonIVPDFReal_pos ha s t).ne').continuousOn

private lemma hasDerivWithinAt_log_pearsonIVPDFReal {a : ℝ} (ha : 1 / 2 < a) (s : ℝ)
    (S : Set ℝ) :
    ∀ x ∈ interior S, HasDerivWithinAt (fun t ↦ Real.log (pearsonIVPDFReal a s t))
      ((deriv fun t ↦ Real.log (pearsonIVPDFReal a s t)) x) (interior S) x := fun x _ ↦
  (hasDerivAt_log_pearsonIVPDFReal ha s x).differentiableAt.hasDerivAt.hasDerivWithinAt

/-- Log-concavity of the Pearson Type IV density on `[m - D, m + D]` where `m = s / (2 * a)` and
`D = √(1 + m ^ 2)`. -/
theorem logConcaveOn_pearsonIVPDFReal {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    let m := s / (2 * a)
    let D := Real.sqrt (1 + m ^ 2)
    Convex.LogConcaveOn (Set.Icc (m - D) (m + D)) (pearsonIVPDFReal a s) := by
  intro m D
  refine Convex.ConcaveOn.logConcaveOn_of_log (fun x _ ↦ pearsonIVPDFReal_pos ha s x) ?_
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (continuousOn_log_pearsonIVPDFReal ha s _) (hasDerivWithinAt_log_pearsonIVPDFReal ha s _)
    (fun x _ ↦ (hasDerivAt_deriv_log_pearsonIVPDFReal ha s x).hasDerivWithinAt)
    (fun x hx ↦ ?_)
  have hx' : x ∈ Icc (m - D) (m + D) := interior_subset hx
  rw [pearsonIV_log_deriv2_eq ha s x]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
    (sub_nonpos.mpr (by nlinarith [hx'.1, hx'.2]))) (sq_nonneg _)

private lemma logConvexOn_pearsonIVPDFReal_of {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {S : Set ℝ}
    (hS : Convex ℝ S)
    (hnonneg : ∀ x ∈ S, (Real.sqrt (1 + (s / (2 * a)) ^ 2)) ^ 2 ≤ (x - s / (2 * a)) ^ 2) :
    Convex.LogConvexOn S (pearsonIVPDFReal a s) := by
  refine Convex.ConvexOn.logConvexOn_of_log (fun x _ ↦ pearsonIVPDFReal_pos ha s x) ?_
  refine convexOn_of_hasDerivWithinAt2_nonneg hS
    (continuousOn_log_pearsonIVPDFReal ha s _) (hasDerivWithinAt_log_pearsonIVPDFReal ha s _)
    (fun x _ ↦ (hasDerivAt_deriv_log_pearsonIVPDFReal ha s x).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [pearsonIV_log_deriv2_eq ha s x]
  exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr (hnonneg x (interior_subset hx))))
    (sq_nonneg _)

/-- Log-convexity of the Pearson Type IV density on the left tail `(-∞, m - D]` where
`m = s / (2 * a)` and `D = √(1 + m ^ 2)`. -/
theorem logConvexOn_pearsonIVPDFReal_Iic {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    let m := s / (2 * a)
    let D := Real.sqrt (1 + m ^ 2)
    Convex.LogConvexOn (Set.Iic (m - D)) (pearsonIVPDFReal a s) := by
  refine logConvexOn_pearsonIVPDFReal_of ha s (convex_Iic _) fun x hx ↦ ?_
  have hD : 0 ≤ Real.sqrt (1 + (s / (2 * a)) ^ 2) := Real.sqrt_nonneg _
  nlinarith [show x ≤ s / (2 * a) - Real.sqrt (1 + (s / (2 * a)) ^ 2) from hx]

/-- Log-convexity of the Pearson Type IV density on the right tail `[m + D, ∞)` where
`m = s / (2 * a)` and `D = √(1 + m ^ 2)`. -/
theorem logConvexOn_pearsonIVPDFReal_Ici {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    let m := s / (2 * a)
    let D := Real.sqrt (1 + m ^ 2)
    Convex.LogConvexOn (Set.Ici (m + D)) (pearsonIVPDFReal a s) := by
  refine logConvexOn_pearsonIVPDFReal_of ha s (convex_Ici _) fun x hx ↦ ?_
  have hD : 0 ≤ Real.sqrt (1 + (s / (2 * a)) ^ 2) := Real.sqrt_nonneg _
  nlinarith [show s / (2 * a) + Real.sqrt (1 + (s / (2 * a)) ^ 2) ≤ x from hx]

end

end

end ProbabilityTheory
