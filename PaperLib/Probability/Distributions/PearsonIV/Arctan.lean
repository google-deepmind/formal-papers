/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.PearsonIV.Basic
public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.Analysis.SpecialFunctions.Gamma.Polygamma
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Arctan-Transformed Pearson Type IV Distribution

This module develops the angular (arctan-transformed) Pearson Type IV distribution on `ℝ` with
shape parameter `a > 1 / 2` and skewness parameter `s : ℝ`, induced by `y = Real.arctan x` from
`ProbabilityTheory.pearsonIVMeasure a s`.

## Main declarations

* `ProbabilityTheory.pearsonIVArctanPDFReal`, `ProbabilityTheory.pearsonIVArctanPDF`: real- and
  `ℝ≥0∞`-valued densities supported on `[-π / 2, π / 2]`.
* `ProbabilityTheory.pearsonIVArctanMeasure`: angular Pearson Type IV measure on `ℝ`, with
  `ProbabilityTheory.isProbabilityMeasure_pearsonIVArctanMeasure` (`1 / 2 < a`), unconditional
  `ProbabilityTheory.isFiniteMeasure_pearsonIVArctanMeasure`, and pushforward identity
  `ProbabilityTheory.map_arctan_pearsonIVMeasure`.
* `ProbabilityTheory.hasDerivAt_log_pearsonIVArctanPDFReal`,
  `ProbabilityTheory.hasDerivAt_deriv_log_pearsonIVArctanPDFReal`,
  `ProbabilityTheory.hasDerivAt_deriv2_log_pearsonIVArctanPDFReal`,
  `ProbabilityTheory.hasDerivAt_deriv3_log_pearsonIVArctanPDFReal`,
  `ProbabilityTheory.antitoneOn_derivs_log_pearsonIVArctanPDFReal`: higher log-derivatives on
  `(-π / 2, π / 2)` and monotonicity on `[0, π / 2)`.
* `ProbabilityTheory.logConcave_pearsonIVArctanPDFReal`, `ProbabilityTheory.pearsonIVArctanMode`,
  `ProbabilityTheory.pearsonIVArctanPDFReal_le_mode`,
  `ProbabilityTheory.pearsonIVArctanPDFReal_mode_eq`: log-concavity and mode for `1 ≤ a`.
* `ProbabilityTheory.variance_id_pearsonIVArctanMeasure_eq_add_conj`,
  `ProbabilityTheory.variance_id_pearsonIVArctanMeasure_le`,
  `ProbabilityTheory.le_variance_id_pearsonIVArctanMeasure`,
  `ProbabilityTheory.two_mul_div_le_variance_id_pearsonIVArctanMeasure`,
  `ProbabilityTheory.variance_id_pearsonIVArctanMeasure_one_two_lt`: trigamma variance identity
  and sharp rational bounds.
* `ProbabilityTheory.skewedCauchyQuantile`, `ProbabilityTheory.hasLaw_tan_skewedCauchyQuantile`,
  `ProbabilityTheory.hasLaw_tan_pi_mul_sub_half`: exact quantile simulation for the skewed Cauchy
  specialization `a = 1`.

All proofs use only standard Lean axioms.
-/

namespace ProbabilityTheory

public section

noncomputable section

open Complex Real Filter Set Topology MeasureTheory intervalIntegral
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Real and Extended Densities and Measure -/

/-- The real-valued density of the arctan-transformed Pearson Type IV distribution with parameters
`a > 1 / 2` and `s : ℝ`; defined to be `0` outside `{y | 1 / 2 < a ∧ |y| ≤ π / 2}`. -/
def pearsonIVArctanPDFReal (a s y : ℝ) : ℝ :=
  if 1 / 2 < a ∧ |y| ≤ Real.pi / 2 then
    pearsonIVConst a s * Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1)
  else 0

/-- Definitional unfolding of `pearsonIVArctanPDFReal`. -/
theorem pearsonIVArctanPDFReal_def (a s y : ℝ) :
    pearsonIVArctanPDFReal a s y =
      if 1 / 2 < a ∧ |y| ≤ Real.pi / 2 then
        pearsonIVConst a s * Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1)
      else 0 := by
  unfold pearsonIVArctanPDFReal
  rfl

/-- Inside `1 / 2 < a` and `|y| ≤ π / 2`, `pearsonIVArctanPDFReal` equals its formula. -/
theorem pearsonIVArctanPDFReal_of_mem {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {y : ℝ}
    (hy : |y| ≤ Real.pi / 2) :
    pearsonIVArctanPDFReal a s y =
      pearsonIVConst a s * Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1) := by
  rw [pearsonIVArctanPDFReal_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨ha, hy⟩)

/-- Outside `1 / 2 < a ∧ |y| ≤ π / 2`, `pearsonIVArctanPDFReal` vanishes. -/
theorem pearsonIVArctanPDFReal_of_notMem {a : ℝ} (s : ℝ) {y : ℝ}
    (h : ¬(1 / 2 < a ∧ |y| ≤ Real.pi / 2)) :
    pearsonIVArctanPDFReal a s y = 0 := by
  rw [pearsonIVArctanPDFReal_def]
  exact ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

/-- The real-valued arctan-transformed Pearson Type IV density is nonnegative everywhere. -/
theorem pearsonIVArctanPDFReal_nonneg (a s y : ℝ) : 0 ≤ pearsonIVArctanPDFReal a s y := by
  by_cases h : 1 / 2 < a ∧ |y| ≤ Real.pi / 2
  · rw [pearsonIVArctanPDFReal_of_mem h.1 s h.2]
    exact mul_nonneg (mul_nonneg (pearsonIVConst_nonneg a s) (Real.exp_pos _).le)
      (Real.rpow_nonneg (sq_nonneg _) _)
  · rw [pearsonIVArctanPDFReal_of_notMem s h]

private lemma mem_Ioo_neg_pi_div_two_pi_div_two {y : ℝ}
    (hy : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  simpa [neg_div] using hy

private lemma abs_le_pi_div_two_of_mem_Ioo {y : ℝ}
    (hy : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) : |y| ≤ Real.pi / 2 :=
  abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩

/-- On the open interval `(-π / 2, π / 2)`, `pearsonIVArctanPDFReal` is strictly positive when
`1 / 2 < a`. -/
theorem pearsonIVArctanPDFReal_pos {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < pearsonIVArctanPDFReal a s y := by
  rw [pearsonIVArctanPDFReal_of_mem ha s (abs_le_pi_div_two_of_mem_Ioo hy)]
  have hcos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo (mem_Ioo_neg_pi_div_two_pi_div_two hy)
  have hc := pearsonIVConst_pos ha s
  positivity

/-- The real-valued arctan-transformed Pearson Type IV density is Borel measurable. -/
@[fun_prop]
theorem measurable_pearsonIVArctanPDFReal (a s : ℝ) :
    Measurable (pearsonIVArctanPDFReal a s) := by
  by_cases ha : 1 / 2 < a
  · have hfn : pearsonIVArctanPDFReal a s =
        fun y ↦ if |y| ≤ Real.pi / 2 then
          pearsonIVConst a s * Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1)
        else 0 := by
      ext y; rw [pearsonIVArctanPDFReal_def]; simp only [ha, true_and]
    rw [hfn]
    refine Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) ?_
      measurable_const
    fun_prop
  · have hfn : pearsonIVArctanPDFReal a s = fun _ ↦ (0 : ℝ) := by
      ext y; exact pearsonIVArctanPDFReal_of_notMem s fun h ↦ ha h.1
    rw [hfn]
    exact measurable_const

private lemma pearsonIVArctanPDFReal_eq_abs_deriv_tan {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    |1 / Real.cos y ^ 2| • pearsonIVPDFReal a s (Real.tan y) =
      pearsonIVArctanPDFReal a s y := by
  have hy' := mem_Ioo_neg_pi_div_two_pi_div_two hy
  have hcos_sq : 0 < Real.cos y ^ 2 := pow_pos (Real.cos_pos_of_mem_Ioo hy') 2
  have htan : 1 + Real.tan y ^ 2 = (Real.cos y ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div hcos_sq.ne', Real.cos_sq_add_sin_sq,
      inv_eq_one_div]
  rw [smul_eq_mul, abs_of_pos (by positivity), pearsonIVPDFReal_of_gt ha,
    pearsonIVArctanPDFReal_of_mem ha s (abs_le_pi_div_two_of_mem_Ioo hy),
    Real.arctan_tan hy'.1 hy'.2, htan, Real.inv_rpow hcos_sq.le, one_div, div_inv_eq_mul,
    show (Real.cos y ^ 2)⁻¹ = (Real.cos y ^ 2) ^ (-1 : ℝ) from
      (Real.rpow_neg_one (Real.cos y ^ 2)).symm]
  calc
    (Real.cos y ^ 2) ^ (-1 : ℝ) *
        (pearsonIVConst a s * Real.exp (s * y) * (Real.cos y ^ 2) ^ a)
      = pearsonIVConst a s * Real.exp (s * y) *
          ((Real.cos y ^ 2) ^ (-1 : ℝ) * (Real.cos y ^ 2) ^ a) := by ring
    _ = pearsonIVConst a s * Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1) := by
        rw [← Real.rpow_add hcos_sq]; ring_nf

private lemma image_tan_Ioo_eq_univ :
    Real.tan '' Set.Ioo (-Real.pi / 2) (Real.pi / 2) = Set.univ := by
  ext x
  simp only [mem_image, mem_Ioo, mem_univ, iff_true]
  refine ⟨Real.arctan x, ⟨?_, Real.arctan_lt_pi_div_two x⟩, Real.tan_arctan x⟩
  rw [show -Real.pi / 2 = -(Real.pi / 2) by ring]
  exact Real.neg_pi_div_two_lt_arctan x

private lemma indicator_Ioo_pearsonIVArctanPDFReal_ae (a s : ℝ) :
    (Set.Ioo (-Real.pi / 2) (Real.pi / 2)).indicator (pearsonIVArctanPDFReal a s) =ᵐ[volume]
      pearsonIVArctanPDFReal a s := by
  have h1 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ -Real.pi / 2 := ae_iff.mpr (by simp)
  have h2 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ Real.pi / 2 := ae_iff.mpr (by simp)
  filter_upwards [h1, h2] with y hy1 hy2
  by_cases h : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)
  · simp [h]
  · rw [indicator_of_notMem h, eq_comm]
    refine pearsonIVArctanPDFReal_of_notMem s ?_
    rintro ⟨_, habs⟩
    have hle := abs_le.mp habs
    exact h ⟨lt_of_le_of_ne (by linarith [hle.1]) hy1.symm, lt_of_le_of_ne hle.2 hy2⟩

private lemma integrableOn_pearsonIVArctanPDFReal_Ioo {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    IntegrableOn (pearsonIVArctanPDFReal a s) (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  have hint_univ : IntegrableOn (pearsonIVPDFReal a s)
      (Real.tan '' Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := by
    rw [image_tan_Ioo_eq_univ, integrableOn_univ]
    exact integrable_pearsonIVPDFReal a s
  have htan := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun y hy ↦ (Real.hasDerivAt_tan_of_mem_Ioo
      (mem_Ioo_neg_pi_div_two_pi_div_two hy)).hasDerivWithinAt)
    (Real.strictMonoOn_tan.injOn.mono
      (fun _ hy ↦ mem_Ioo_neg_pi_div_two_pi_div_two hy))
    (pearsonIVPDFReal a s)).mp hint_univ
  exact htan.congr_fun
    (fun y hy ↦ pearsonIVArctanPDFReal_eq_abs_deriv_tan ha s hy) measurableSet_Ioo

/-- The real-valued arctan-transformed Pearson Type IV density is Lebesgue integrable on `ℝ` for
every `(a, s)`. -/
theorem integrable_pearsonIVArctanPDFReal (a s : ℝ) :
    Integrable (pearsonIVArctanPDFReal a s) volume := by
  rcases lt_or_ge (1 / 2) a with ha | ha
  · have hind : Integrable
        ((Set.Ioo (-Real.pi / 2) (Real.pi / 2)).indicator (pearsonIVArctanPDFReal a s)) :=
      (integrableOn_pearsonIVArctanPDFReal_Ioo ha s).integrable_indicator measurableSet_Ioo
    exact hind.congr (indicator_Ioo_pearsonIVArctanPDFReal_ae a s)
  · have hfn : pearsonIVArctanPDFReal a s = fun _ ↦ (0 : ℝ) := by
      ext y; exact pearsonIVArctanPDFReal_of_notMem s fun h ↦ ha.not_gt h.1
    rw [hfn]
    exact integrable_zero ℝ ℝ volume

/-- For `1 / 2 < a`, the arctan-transformed Pearson Type IV real density integrates to `1`. -/
theorem integral_pearsonIVArctanPDFReal {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    ∫ y, pearsonIVArctanPDFReal a s y = 1 := by
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun y hy ↦ (Real.hasDerivAt_tan_of_mem_Ioo
      (mem_Ioo_neg_pi_div_two_pi_div_two hy)).hasDerivWithinAt)
    (Real.strictMonoOn_tan.injOn.mono
      (fun _ hy ↦ mem_Ioo_neg_pi_div_two_pi_div_two hy))
    (pearsonIVPDFReal a s)
  rw [image_tan_Ioo_eq_univ, setIntegral_univ, integral_pearsonIVPDFReal ha s] at hsub
  have hcongr : (∫ y in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
      |1 / Real.cos y ^ 2| • pearsonIVPDFReal a s (Real.tan y)) =
      ∫ y in Set.Ioo (-Real.pi / 2) (Real.pi / 2), pearsonIVArctanPDFReal a s y :=
    setIntegral_congr_fun measurableSet_Ioo
      (fun y hy ↦ pearsonIVArctanPDFReal_eq_abs_deriv_tan ha s hy)
  rw [← MeasureTheory.integral_congr_ae (indicator_Ioo_pearsonIVArctanPDFReal_ae a s),
    MeasureTheory.integral_indicator measurableSet_Ioo, ← hcongr, ← hsub]

/-- The `ℝ≥0∞`-valued density of the arctan-transformed Pearson Type IV distribution. -/
def pearsonIVArctanPDF (a s y : ℝ) : ENNReal :=
  ENNReal.ofReal (pearsonIVArctanPDFReal a s y)

/-- Application formula for `pearsonIVArctanPDF`. -/
@[simp]
theorem pearsonIVArctanPDF_apply (a s y : ℝ) :
    pearsonIVArctanPDF a s y = ENNReal.ofReal (pearsonIVArctanPDFReal a s y) := by
  unfold pearsonIVArctanPDF
  rfl

/-- The arctan-transformed Pearson Type IV measure on `ℝ` with shape `a` and skewness `s`.
For `a ≤ 1 / 2`, this is the zero measure. -/
def pearsonIVArctanMeasure (a s : ℝ) : Measure ℝ :=
  volume.withDensity (pearsonIVArctanPDF a s)

/-- Defining `withDensity` presentation of `pearsonIVArctanMeasure`. -/
theorem pearsonIVArctanMeasure_def (a s : ℝ) :
    pearsonIVArctanMeasure a s = volume.withDensity (pearsonIVArctanPDF a s) := by
  unfold pearsonIVArctanMeasure
  rfl

private lemma lintegral_pearsonIVArctanPDF_eq_one {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    ∫⁻ y, pearsonIVArctanPDF a s y = 1 := by
  simp_rw [pearsonIVArctanPDF_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pearsonIVArctanPDFReal a s)
    (ae_of_all _ (pearsonIVArctanPDFReal_nonneg a s)), integral_pearsonIVArctanPDFReal ha s,
    ENNReal.ofReal_one]

/-- For `1 / 2 < a`, `pearsonIVArctanMeasure a s` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_pearsonIVArctanMeasure {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    IsProbabilityMeasure (pearsonIVArctanMeasure a s) := by
  constructor
  rw [pearsonIVArctanMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_pearsonIVArctanPDF_eq_one ha s]

/-- `pearsonIVArctanMeasure a s` is a finite measure for every `(a, s)`, including the degenerate
zero-measure branch `a ≤ 1 / 2`. -/
instance isFiniteMeasure_pearsonIVArctanMeasure (a s : ℝ) :
    IsFiniteMeasure (pearsonIVArctanMeasure a s) := by
  rcases lt_or_ge (1 / 2) a with ha | ha
  · have : IsProbabilityMeasure (pearsonIVArctanMeasure a s) :=
      isProbabilityMeasure_pearsonIVArctanMeasure ha s
    infer_instance
  · have hzero : pearsonIVArctanMeasure a s = 0 := by
      have hpdf : pearsonIVArctanPDF a s = 0 := by
        funext y
        simp [pearsonIVArctanPDF_apply, pearsonIVArctanPDFReal_of_notMem s fun h ↦ ha.not_gt h.1]
      rw [pearsonIVArctanMeasure_def, hpdf, withDensity_zero]
    rw [hzero]
    infer_instance

private lemma setLIntegral_pearsonIVArctanPDF_inter_Ioo (a s : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    ∫⁻ y in A ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2), pearsonIVArctanPDF a s y =
      ∫⁻ y in A, pearsonIVArctanPDF a s y := by
  have hS : MeasurableSet (A ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := hA.inter measurableSet_Ioo
  rw [← lintegral_indicator hS, ← lintegral_indicator hA]
  refine lintegral_congr_ae ?_
  filter_upwards [indicator_Ioo_pearsonIVArctanPDFReal_ae a s] with y hy
  by_cases hyA : y ∈ A
  · by_cases hyI : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)
    · simp [hyA, hyI]
    · simp only [hyA, hyI, mem_inter_iff, and_false, not_false_eq_true, indicator_of_notMem,
        indicator_of_mem, pearsonIVArctanPDF_apply]
      rw [indicator_of_notMem hyI] at hy
      rw [← hy, ENNReal.ofReal_zero]
  · simp [hyA]

private lemma preimage_arctan_eq_image_tan (A : Set ℝ) :
    Real.arctan ⁻¹' A = Real.tan '' (A ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  ext x
  simp only [mem_preimage, mem_image, mem_inter_iff, mem_Ioo]
  constructor
  · intro hx
    refine ⟨Real.arctan x, ⟨hx, ?_, Real.arctan_lt_pi_div_two x⟩, Real.tan_arctan x⟩
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring]
    exact Real.neg_pi_div_two_lt_arctan x
  · rintro ⟨y, ⟨hyA, hy1, hy2⟩, rfl⟩
    have hy1' : -(Real.pi / 2) < y := by linarith
    rwa [Real.arctan_tan hy1' hy2]

/-- Pushing `pearsonIVMeasure a s` forward along `Real.arctan` produces
`pearsonIVArctanMeasure a s` for every `1 / 2 < a` and `s : ℝ`. -/
theorem map_arctan_pearsonIVMeasure {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    (pearsonIVMeasure a s).map Real.arctan = pearsonIVArctanMeasure a s := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply Real.continuous_arctan.measurable hA, pearsonIVMeasure_def,
    pearsonIVArctanMeasure_def, withDensity_apply _ (hA.preimage Real.continuous_arctan.measurable),
    withDensity_apply _ hA, preimage_arctan_eq_image_tan A]
  have hS : MeasurableSet (A ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := hA.inter measurableSet_Ioo
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul hS
    (fun y hy ↦ (Real.hasDerivAt_tan_of_mem_Ioo
      (mem_Ioo_neg_pi_div_two_pi_div_two hy.2)).hasDerivWithinAt)
    (Real.strictMonoOn_tan.injOn.mono
      (fun _ hy ↦ mem_Ioo_neg_pi_div_two_pi_div_two hy.2))
    (pearsonIVPDF a s)
  rw [hsub]
  have hcongr1 :
      ∫⁻ y in A ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
        ENNReal.ofReal |1 / Real.cos y ^ 2| * pearsonIVPDF a s (Real.tan y) =
      ∫⁻ y in A ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2), pearsonIVArctanPDF a s y := by
    refine setLIntegral_congr_fun hS fun y hy ↦ ?_
    rw [pearsonIVPDF_apply, pearsonIVArctanPDF_apply,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← smul_eq_mul,
      pearsonIVArctanPDFReal_eq_abs_deriv_tan ha s hy.2]
  rw [hcongr1, setLIntegral_pearsonIVArctanPDF_inter_Ioo a s hA]

/-! ### 2. Logarithmic Derivatives, Monotonicity, Log-Concavity, and Mode -/

private lemma log_pearsonIVArctanPDFReal_eq_on_Ioo {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Real.log (pearsonIVArctanPDFReal a s y) =
      Real.log (pearsonIVConst a s) + s * y + 2 * (a - 1) * Real.log (Real.cos y) := by
  have hcos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo (mem_Ioo_neg_pi_div_two_pi_div_two hy)
  have hcos_sq : 0 < Real.cos y ^ 2 := pow_pos hcos 2
  have hc : pearsonIVConst a s ≠ 0 := (pearsonIVConst_pos ha s).ne'
  have hexp : Real.exp (s * y) ≠ 0 := (Real.exp_pos _).ne'
  rw [pearsonIVArctanPDFReal_of_mem ha s (abs_le_pi_div_two_of_mem_Ioo hy),
    Real.log_mul (mul_ne_zero hc hexp) (Real.rpow_pos_of_pos hcos_sq _).ne',
    Real.log_mul hc hexp, Real.log_exp, Real.log_rpow hcos_sq,
    Real.log_pow, Nat.cast_ofNat]
  ring

/-- First derivative of `t ↦ Real.log (pearsonIVArctanPDFReal a s t)` on `(-π / 2, π / 2)`. -/
theorem hasDerivAt_log_pearsonIVArctanPDFReal {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (fun t ↦ Real.log (pearsonIVArctanPDFReal a s t))
      (s - 2 * (a - 1) * Real.tan y) y := by
  have hev : (fun t ↦ Real.log (pearsonIVArctanPDFReal a s t)) =ᶠ[𝓝 y]
      fun t ↦ Real.log (pearsonIVConst a s) + s * t + 2 * (a - 1) * Real.log (Real.cos t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact log_pearsonIVArctanPDFReal_eq_on_Ioo ha s ht
  have hcos : Real.cos y ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (mem_Ioo_neg_pi_div_two_pi_div_two hy)).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (pearsonIVConst a s) + s * t) s y := by
    simpa using ((hasDerivAt_id y).const_mul s).const_add (Real.log (pearsonIVConst a s))
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * (a - 1) * Real.log (Real.cos t))
      (2 * (a - 1) * (-Real.sin y / Real.cos y)) y :=
    ((Real.hasDerivAt_cos y).log hcos).const_mul (2 * (a - 1))
  refine ((h1.add h2).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  ring

/-- Second derivative of `t ↦ Real.log (pearsonIVArctanPDFReal a s t)` on `(-π / 2, π / 2)`. -/
theorem hasDerivAt_deriv_log_pearsonIVArctanPDFReal {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (deriv fun t ↦ Real.log (pearsonIVArctanPDFReal a s t))
      (-(2 * (a - 1) / Real.cos y ^ 2)) y := by
  have hev : (deriv fun t ↦ Real.log (pearsonIVArctanPDFReal a s t)) =ᶠ[𝓝 y]
      fun t ↦ s - 2 * (a - 1) * Real.tan t := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact (hasDerivAt_log_pearsonIVArctanPDFReal ha s ht).deriv
  have htan := (Real.hasDerivAt_tan_of_mem_Ioo (mem_Ioo_neg_pi_div_two_pi_div_two hy)).const_mul
    (2 * (a - 1))
  refine ((htan.const_sub s).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Third derivative of `t ↦ Real.log (pearsonIVArctanPDFReal a s t)` on `(-π / 2, π / 2)`. -/
theorem hasDerivAt_deriv2_log_pearsonIVArctanPDFReal {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (deriv^[2] fun t ↦ Real.log (pearsonIVArctanPDFReal a s t))
      (-(4 * (a - 1) * Real.tan y / Real.cos y ^ 2)) y := by
  have hev : (deriv^[2] fun t ↦ Real.log (pearsonIVArctanPDFReal a s t)) =ᶠ[𝓝 y]
      fun t ↦ -(2 * (a - 1)) * (Real.cos t ^ 2)⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    change deriv (deriv fun u ↦ Real.log (pearsonIVArctanPDFReal a s u)) t = _
    rw [(hasDerivAt_deriv_log_pearsonIVArctanPDFReal ha s ht).deriv]
    ring
  have hcos : Real.cos y ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (mem_Ioo_neg_pi_div_two_pi_div_two hy)).ne'
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ 2) (2 * Real.cos y * (-Real.sin y)) y := by
    refine ((Real.hasDerivAt_cos y).pow 2).congr_deriv ?_
    ring
  have hinv := (hsq.inv (pow_ne_zero 2 hcos)).const_mul (-(2 * (a - 1)))
  refine (hinv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  ring

/-- Fourth derivative of `t ↦ Real.log (pearsonIVArctanPDFReal a s t)` on `(-π / 2, π / 2)`. -/
theorem hasDerivAt_deriv3_log_pearsonIVArctanPDFReal {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (deriv^[3] fun t ↦ Real.log (pearsonIVArctanPDFReal a s t))
      (-(4 * (a - 1) * (1 + 2 * Real.sin y ^ 2) / Real.cos y ^ 4)) y := by
  have hev : (deriv^[3] fun t ↦ Real.log (pearsonIVArctanPDFReal a s t)) =ᶠ[𝓝 y]
      fun t ↦ -(4 * (a - 1)) * (Real.tan t / Real.cos t ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    change deriv (deriv^[2] fun u ↦ Real.log (pearsonIVArctanPDFReal a s u)) t = _
    rw [(hasDerivAt_deriv2_log_pearsonIVArctanPDFReal ha s ht).deriv]
    ring
  have hcos : Real.cos y ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (mem_Ioo_neg_pi_div_two_pi_div_two hy)).ne'
  have hnum := Real.hasDerivAt_tan_of_mem_Ioo (mem_Ioo_neg_pi_div_two_pi_div_two hy)
  have hden : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ 2) (2 * Real.cos y * (-Real.sin y)) y := by
    refine ((Real.hasDerivAt_cos y).pow 2).congr_deriv ?_
    ring
  have hdiv := (hnum.div hden (pow_ne_zero 2 hcos)).const_mul (-(4 * (a - 1)))
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  have hcs := Real.cos_sq_add_sin_sq y
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  nlinarith [hcs]

private lemma Ico_zero_subset_Ioo : Set.Ico 0 (Real.pi / 2) ⊆ Set.Ioo (-Real.pi / 2) (Real.pi / 2)
    :=
  fun _ hy ↦ ⟨by linarith [Real.pi_pos, hy.1], hy.2⟩

/-- For `1 ≤ a`, the first four derivatives of `t ↦ Real.log (pearsonIVArctanPDFReal a s t)` are
all antitone on `[0, π / 2)`. -/
theorem antitoneOn_derivs_log_pearsonIVArctanPDFReal {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    AntitoneOn (deriv fun t ↦ Real.log (pearsonIVArctanPDFReal a s t)) (Set.Ico 0 (Real.pi / 2)) ∧
      AntitoneOn (deriv^[2] fun t ↦ Real.log (pearsonIVArctanPDFReal a s t))
        (Set.Ico 0 (Real.pi / 2)) ∧
      AntitoneOn (deriv^[3] fun t ↦ Real.log (pearsonIVArctanPDFReal a s t))
        (Set.Ico 0 (Real.pi / 2)) ∧
      AntitoneOn (deriv^[4] fun t ↦ Real.log (pearsonIVArctanPDFReal a s t))
        (Set.Ico 0 (Real.pi / 2)) := by
  have ha0 : 1 / 2 < a := by linarith
  have ha1 : 0 ≤ a - 1 := sub_nonneg.mpr ha
  have hcos_pos : ∀ y ∈ Set.Ico 0 (Real.pi / 2), 0 < Real.cos y := fun _ hy ↦
    Real.cos_pos_of_mem_Ioo (mem_Ioo_neg_pi_div_two_pi_div_two (Ico_zero_subset_Ioo hy))
  have hcos_anti : AntitoneOn Real.cos (Set.Ico 0 (Real.pi / 2)) := fun x hx y hy hxy ↦
    Real.strictAntiOn_cos.antitoneOn ⟨hx.1, hx.2.le.trans (by linarith [Real.pi_pos])⟩
      ⟨hy.1, hy.2.le.trans (by linarith [Real.pi_pos])⟩ hxy
  have hsin_mono : MonotoneOn Real.sin (Set.Ico 0 (Real.pi / 2)) := fun x hx y hy hxy ↦
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, hx.1], hx.2.le⟩
      ⟨by linarith [Real.pi_pos, hy.1], hy.2.le⟩ hxy
  have hsin_nn : ∀ y ∈ Set.Ico 0 (Real.pi / 2), 0 ≤ Real.sin y := fun _ hy ↦
    Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (hy.2.le.trans (by linarith [Real.pi_pos]))
  have htan_mono : MonotoneOn Real.tan (Set.Ico 0 (Real.pi / 2)) := fun x hx y hy hxy ↦
    Real.strictMonoOn_tan.monotoneOn
      (mem_Ioo_neg_pi_div_two_pi_div_two (Ico_zero_subset_Ioo hx))
      (mem_Ioo_neg_pi_div_two_pi_div_two (Ico_zero_subset_Ioo hy)) hxy
  have htan_nn : ∀ y ∈ Set.Ico 0 (Real.pi / 2), 0 ≤ Real.tan y := fun y hy ↦ by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (hsin_nn y hy) (hcos_pos y hy).le
  have hinv_cos2_mono : MonotoneOn (fun y ↦ (Real.cos y ^ 2)⁻¹) (Set.Ico 0 (Real.pi / 2)) :=
    fun x hx y hy hxy ↦ inv_anti₀ (pow_pos (hcos_pos y hy) 2)
      (pow_le_pow_left₀ (hcos_pos y hy).le (hcos_anti hx hy hxy) 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [(hasDerivAt_log_pearsonIVArctanPDFReal ha0 s (Ico_zero_subset_Ioo hx)).deriv,
      (hasDerivAt_log_pearsonIVArctanPDFReal ha0 s (Ico_zero_subset_Ioo hy)).deriv]
    have htan := htan_mono hx hy hxy
    nlinarith
  · intro x hx y hy hxy
    change deriv (deriv fun t ↦ Real.log (pearsonIVArctanPDFReal a s t)) y ≤
      deriv (deriv fun t ↦ Real.log (pearsonIVArctanPDFReal a s t)) x
    rw [(hasDerivAt_deriv_log_pearsonIVArctanPDFReal ha0 s (Ico_zero_subset_Ioo hx)).deriv,
      (hasDerivAt_deriv_log_pearsonIVArctanPDFReal ha0 s (Ico_zero_subset_Ioo hy)).deriv]
    have hinv := hinv_cos2_mono hx hy hxy
    simp only [div_eq_mul_inv]
    nlinarith
  · intro x hx y hy hxy
    change deriv (deriv^[2] fun t ↦ Real.log (pearsonIVArctanPDFReal a s t)) y ≤
      deriv (deriv^[2] fun t ↦ Real.log (pearsonIVArctanPDFReal a s t)) x
    rw [(hasDerivAt_deriv2_log_pearsonIVArctanPDFReal ha0 s (Ico_zero_subset_Ioo hx)).deriv,
      (hasDerivAt_deriv2_log_pearsonIVArctanPDFReal ha0 s (Ico_zero_subset_Ioo hy)).deriv]
    have htan := htan_mono hx hy hxy
    have hinv := hinv_cos2_mono hx hy hxy
    have hprod : Real.tan x * (Real.cos x ^ 2)⁻¹ ≤ Real.tan y * (Real.cos y ^ 2)⁻¹ :=
      mul_le_mul htan hinv (by positivity) (htan_nn y hy)
    simp only [div_eq_mul_inv, mul_assoc]
    nlinarith
  · intro x hx y hy hxy
    change deriv (deriv^[3] fun t ↦ Real.log (pearsonIVArctanPDFReal a s t)) y ≤
      deriv (deriv^[3] fun t ↦ Real.log (pearsonIVArctanPDFReal a s t)) x
    rw [(hasDerivAt_deriv3_log_pearsonIVArctanPDFReal ha0 s (Ico_zero_subset_Ioo hx)).deriv,
      (hasDerivAt_deriv3_log_pearsonIVArctanPDFReal ha0 s (Ico_zero_subset_Ioo hy)).deriv]
    have hsin2 : Real.sin x ^ 2 ≤ Real.sin y ^ 2 :=
      pow_le_pow_left₀ (hsin_nn x hx) (hsin_mono hx hy hxy) 2
    have hinv4 : (Real.cos x ^ 4)⁻¹ ≤ (Real.cos y ^ 4)⁻¹ :=
      inv_anti₀ (pow_pos (hcos_pos y hy) 4)
        (pow_le_pow_left₀ (hcos_pos y hy).le (hcos_anti hx hy hxy) 4)
    have hprod : (1 + 2 * Real.sin x ^ 2) * (Real.cos x ^ 4)⁻¹ ≤
        (1 + 2 * Real.sin y ^ 2) * (Real.cos y ^ 4)⁻¹ :=
      mul_le_mul (by linarith) hinv4 (by positivity) (by positivity)
    simp only [div_eq_mul_inv, mul_assoc]
    nlinarith

private lemma pearsonIVArctanPDFReal_eq_zero_of_notMem_Ioo {a : ℝ} (ha : 1 < a) (s : ℝ) {y : ℝ}
    (hy : y ∉ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    pearsonIVArctanPDFReal a s y = 0 := by
  have ha0 : 1 / 2 < a := by linarith
  by_cases habs : 1 / 2 < a ∧ |y| ≤ Real.pi / 2
  · have hle := abs_le.mp habs.2
    have hcos0 : Real.cos y = 0 := by
      rcases eq_or_lt_of_le hle.1 with h1 | h1
      · rw [← h1, Real.cos_neg, Real.cos_pi_div_two]
      · rcases eq_or_lt_of_le hle.2 with h2 | h2
        · rw [h2, Real.cos_pi_div_two]
        · exact False.elim (hy ⟨by linarith, h2⟩)
    rw [pearsonIVArctanPDFReal_of_mem ha0 s habs.2, hcos0, sq, mul_zero,
      Real.zero_rpow (sub_ne_zero.mpr ha.ne'), mul_zero]
  · exact pearsonIVArctanPDFReal_of_notMem s habs

private lemma logConcave_of_logConcaveOn_zero_outside {S : Set ℝ} {f : ℝ → ℝ}
    (hf : Convex.LogConcaveOn S f) (hzero : ∀ y ∉ S, f y = 0) :
    TauCeti.LogConcave (fun y ↦ ENNReal.ofReal (f y)) := by
  refine TauCeti.logConcave_def.mpr fun x y c d hc hd hcd ↦ ?_
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · have hxy : c • x + d • y ∈ S := hf.convex hx hy hc hd hcd
      have hfx : 0 ≤ f x := hf.nonneg hx
      have hfy : 0 ≤ f y := hf.nonneg hy
      rw [ENNReal.ofReal_rpow_of_nonneg hfx hc, ENNReal.ofReal_rpow_of_nonneg hfy hd,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hfx c)]
      exact ENNReal.ofReal_le_ofReal (hf.apply_ge hx hy hc hd hcd)
    · rcases eq_or_lt_of_le hd with rfl | hd_pos
      · simp only [add_zero] at hcd
        subst hcd
        simp
      · simp [hzero y hy, ENNReal.zero_rpow_of_pos hd_pos]
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [zero_add] at hcd
      subst hcd
      simp
    · simp [hzero x hx, ENNReal.zero_rpow_of_pos hc_pos]

/-- For `1 ≤ a`, `pearsonIVArctanPDFReal a s` is log-concave on `ℝ` in the `ℝ≥0∞`-valued
sense `TauCeti.LogConcave`. -/
theorem logConcave_pearsonIVArctanPDFReal {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    TauCeti.LogConcave (fun y ↦ ENNReal.ofReal (pearsonIVArctanPDFReal a s y)) := by
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · have hcc : Convex ℝ (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := convex_Icc _ _
    have hind : TauCeti.LogConcave
        ((Set.Icc (-Real.pi / 2) (Real.pi / 2)).indicator fun _ ↦ (1 : ENNReal)) :=
      hcc.logConcave_indicator 1
    have hexp : TauCeti.LogConcave
        (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (Real.log (pearsonIVConst 1 s) + s * y))) := by
      refine TauCeti.logConcave_ofReal_exp_iff.mpr ⟨convex_univ, fun x _ y _ c d _ _ hcd ↦ ?_⟩
      simp only [smul_eq_mul]
      have hlin : c * Real.log (pearsonIVConst 1 s) + d * Real.log (pearsonIVConst 1 s) =
          Real.log (pearsonIVConst 1 s) := by
        rw [← add_mul, hcd, one_mul]
      linarith
    refine TauCeti.logConcave_def.mpr fun x y c d hc hd hcd ↦ ?_
    have hm := (hind.mul hexp).rpow_mul_rpow_le (x := x) (y := y) hc hd hcd
    have heq (t : ℝ) : ENNReal.ofReal (pearsonIVArctanPDFReal 1 s t) =
        ((Set.Icc (-Real.pi / 2) (Real.pi / 2)).indicator (fun _ ↦ (1 : ENNReal)) t) *
          ENNReal.ofReal (Real.exp (Real.log (pearsonIVConst 1 s) + s * t)) := by
      have ha12 : (1 / 2 : ℝ) < 1 := by norm_num
      have hC : 0 < pearsonIVConst 1 s := pearsonIVConst_pos ha12 s
      by_cases ht : t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)
      · have habs : |t| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        rw [indicator_of_mem ht, one_mul, pearsonIVArctanPDFReal_of_mem ha12 s habs,
          sub_self, Real.rpow_zero, mul_one, Real.exp_add, Real.exp_log hC]
      · have habs : ¬(1 / 2 < (1 : ℝ) ∧ |t| ≤ Real.pi / 2) := fun ⟨_, h⟩ ↦ by
          have := abs_le.mp h
          exact ht ⟨by linarith [this.1], this.2⟩
        rw [indicator_of_notMem ht, zero_mul, pearsonIVArctanPDFReal_of_notMem s habs,
          ENNReal.ofReal_zero]
    simpa only [Pi.mul_apply, ← heq] using hm
  · have ha0 : 1 / 2 < a := by linarith
    have hlc : Convex.LogConcaveOn (Set.Ioo (-Real.pi / 2) (Real.pi / 2))
        (pearsonIVArctanPDFReal a s) := by
      refine Convex.ConcaveOn.logConcaveOn_of_log
        (fun y hy ↦ pearsonIVArctanPDFReal_pos ha0 s hy) ?_
      have hcont : ContinuousOn (fun t ↦ Real.log (pearsonIVArctanPDFReal a s t))
          (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := fun y hy ↦
        ((hasDerivAt_log_pearsonIVArctanPDFReal ha0 s hy).continuousAt).continuousWithinAt
      refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioo _ _) hcont
        (fun y hy ↦ (hasDerivAt_log_pearsonIVArctanPDFReal ha0 s
          (interior_subset hy)).differentiableAt.hasDerivAt.hasDerivWithinAt)
        (fun y hy ↦ (hasDerivAt_deriv_log_pearsonIVArctanPDFReal ha0 s
          (interior_subset hy)).hasDerivWithinAt)
        (fun y hy ↦ ?_)
      have hcos_sq : 0 ≤ Real.cos y ^ 2 := sq_nonneg _
      have ha1 : 0 ≤ a - 1 := sub_nonneg.mpr ha
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg two_pos.le ha1) hcos_sq)
    exact logConcave_of_logConcaveOn_zero_outside hlc
      (fun y hy ↦ pearsonIVArctanPDFReal_eq_zero_of_notMem_Ioo ha_gt s hy)

/-- The mode of the arctan-transformed Pearson Type IV density for `1 ≤ a`:
`arctan (s / (2 * (a - 1)))` when `1 < a`, and `π / 2` (if `0 ≤ s`) or `-π / 2` (if `s < 0`)
when `a ≤ 1`. -/
def pearsonIVArctanMode (a s : ℝ) : ℝ :=
  if 1 < a then Real.arctan (s / (2 * (a - 1)))
  else if 0 ≤ s then Real.pi / 2 else -Real.pi / 2

/-- Definitional unfolding of `pearsonIVArctanMode`. -/
theorem pearsonIVArctanMode_def (a s : ℝ) :
    pearsonIVArctanMode a s =
      if 1 < a then Real.arctan (s / (2 * (a - 1)))
      else if 0 ≤ s then Real.pi / 2 else -Real.pi / 2 := by
  unfold pearsonIVArctanMode
  rfl

/-- Global mode bound: for `1 ≤ a`, `pearsonIVArctanPDFReal a s` attains its global maximum at
`pearsonIVArctanMode a s`. -/
theorem pearsonIVArctanPDFReal_le_mode {a : ℝ} (ha : 1 ≤ a) (s y : ℝ) :
    pearsonIVArctanPDFReal a s y ≤ pearsonIVArctanPDFReal a s (pearsonIVArctanMode a s) := by
  have ha0 : 1 / 2 < a := by linarith
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · have hm_eq : pearsonIVArctanMode 1 s = if 0 ≤ s then Real.pi / 2 else -Real.pi / 2 := by
      rw [pearsonIVArctanMode_def, ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl 1 h)]
    by_cases hy : 1 / 2 < (1 : ℝ) ∧ |y| ≤ Real.pi / 2
    · rw [hm_eq, pearsonIVArctanPDFReal_of_mem ha0 s hy.2]
      split_ifs with hs
      · have habs : |Real.pi / 2| ≤ Real.pi / 2 :=
          abs_le.mpr ⟨by linarith [Real.pi_pos], le_rfl⟩
        rw [pearsonIVArctanPDFReal_of_mem ha0 s habs]
        simp only [sub_self, Real.rpow_zero, mul_one]
        have hle := (abs_le.mp hy.2).2
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (pearsonIVConst_nonneg 1 s)
      · have habs : |-Real.pi / 2| ≤ Real.pi / 2 :=
          abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        rw [pearsonIVArctanPDFReal_of_mem ha0 s habs]
        simp only [sub_self, Real.rpow_zero, mul_one]
        have hle := (abs_le.mp hy.2).1
        have hs' : s < 0 := lt_of_not_ge hs
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (pearsonIVConst_nonneg 1 s)
    · rw [pearsonIVArctanPDFReal_of_notMem s hy]
      exact pearsonIVArctanPDFReal_nonneg 1 s _
  · have hm_eq : pearsonIVArctanMode a s = Real.arctan (s / (2 * (a - 1))) := by
      rw [pearsonIVArctanMode_def]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ha_gt)
    set m : ℝ := Real.arctan (s / (2 * (a - 1)))
    have hm_mem : m ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by rw [show -Real.pi / 2 = -(Real.pi / 2) by ring]; exact Real.neg_pi_div_two_lt_arctan _,
        Real.arctan_lt_pi_div_two _⟩
    rw [hm_eq]
    by_cases hy : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)
    · have hs_eq : s = 2 * (a - 1) * Real.tan m := by
        rw [Real.tan_arctan]; field_simp [(by linarith : a - 1 ≠ 0)]
      rcases lt_trichotomy y m with hlt | rfl | hgt
      · have hcont : ContinuousOn (fun t ↦ Real.log (pearsonIVArctanPDFReal a s t))
            (Set.Icc y m) := fun t ht ↦
          ((hasDerivAt_log_pearsonIVArctanPDFReal ha0 s
            ⟨hy.1.trans_le ht.1, ht.2.trans_lt hm_mem.2⟩).continuousAt).continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
          (fun t ↦ Real.log (pearsonIVArctanPDFReal a s t))
          (fun t ↦ s - 2 * (a - 1) * Real.tan t) hlt hcont fun t ht ↦
          hasDerivAt_log_pearsonIVArctanPDFReal ha0 s ⟨hy.1.trans ht.1, ht.2.trans hm_mem.2⟩
        have hc_lt_m : Real.tan c < Real.tan m := Real.strictMonoOn_tan
          (mem_Ioo_neg_pi_div_two_pi_div_two ⟨hy.1.trans hc.1, hc.2.trans hm_mem.2⟩)
          (mem_Ioo_neg_pi_div_two_pi_div_two hm_mem) hc.2
        have hderiv_pos : 0 < s - 2 * (a - 1) * Real.tan c := by rw [hs_eq]; nlinarith
        rw [hslope, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hderiv_pos
        exact ((Real.log_lt_log_iff (pearsonIVArctanPDFReal_pos ha0 s hy)
          (pearsonIVArctanPDFReal_pos ha0 s hm_mem)).mp (by linarith)).le
      · exact le_rfl
      · have hcont : ContinuousOn (fun t ↦ Real.log (pearsonIVArctanPDFReal a s t))
            (Set.Icc m y) := fun t ht ↦
          ((hasDerivAt_log_pearsonIVArctanPDFReal ha0 s
            ⟨hm_mem.1.trans_le ht.1, ht.2.trans_lt hy.2⟩).continuousAt).continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
          (fun t ↦ Real.log (pearsonIVArctanPDFReal a s t))
          (fun t ↦ s - 2 * (a - 1) * Real.tan t) hgt hcont fun t ht ↦
          hasDerivAt_log_pearsonIVArctanPDFReal ha0 s ⟨hm_mem.1.trans ht.1, ht.2.trans hy.2⟩
        have hm_lt_c : Real.tan m < Real.tan c := Real.strictMonoOn_tan
          (mem_Ioo_neg_pi_div_two_pi_div_two hm_mem)
          (mem_Ioo_neg_pi_div_two_pi_div_two ⟨hm_mem.1.trans hc.1, hc.2.trans hy.2⟩) hc.1
        have hderiv_neg : s - 2 * (a - 1) * Real.tan c < 0 := by rw [hs_eq]; nlinarith
        rw [hslope, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul] at hderiv_neg
        exact ((Real.log_lt_log_iff (pearsonIVArctanPDFReal_pos ha0 s hy)
          (pearsonIVArctanPDFReal_pos ha0 s hm_mem)).mp (by linarith)).le
    · rw [pearsonIVArctanPDFReal_eq_zero_of_notMem_Ioo ha_gt s hy]
      exact pearsonIVArctanPDFReal_nonneg a s m

/-- Closed-form mode value of `pearsonIVArctanPDFReal a s` for `1 < a`. -/
theorem pearsonIVArctanPDFReal_mode_eq {a : ℝ} (ha : 1 < a) (s : ℝ) :
    pearsonIVArctanPDFReal a s (Real.arctan (s / (2 * (a - 1)))) =
      pearsonIVConst a s *
        (Real.exp (2 * (s / (2 * (a - 1))) * Real.arctan (s / (2 * (a - 1)))) /
          (1 + (s / (2 * (a - 1))) ^ 2)) ^ (a - 1) := by
  have ha0 : 1 / 2 < a := by linarith
  set u : ℝ := s / (2 * (a - 1))
  have hm_abs : |Real.arctan u| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan u).le, (Real.arctan_lt_pi_div_two u).le⟩
  rw [pearsonIVArctanPDFReal_of_mem ha0 s hm_abs]
  have hs_eq : s * Real.arctan u = (2 * u * Real.arctan u) * (a - 1) := by
    dsimp [u]; field_simp [(by linarith : a - 1 ≠ 0)]
  have hcos_sq : Real.cos (Real.arctan u) ^ 2 = (1 + u ^ 2)⁻¹ := by
    rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]
  have hexp_eq : Real.exp (s * Real.arctan u) =
      Real.exp (2 * u * Real.arctan u) ^ (a - 1) := by
    rw [hs_eq, ← Real.exp_mul (2 * u * Real.arctan u) (a - 1)]
  rw [hexp_eq, hcos_sq, mul_assoc, ← Real.mul_rpow (Real.exp_pos _).le (by positivity),
    ← div_eq_mul_inv]

/-! ### 3. Trigamma Variance Formula and Sharp Bounds -/

private lemma polygamma_one_conj {z : ℂ} (hz : 0 < z.re) :
    Complex.polygamma 1 (starRingEnd ℂ z) = starRingEnd ℂ (Complex.polygamma 1 z) := by
  have hz_ne (m : ℕ) : z ≠ -m := fun h ↦ by
    have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hzc_ne (m : ℕ) : starRingEnd ℂ z ≠ -m := fun h ↦ by
    have := congrArg Complex.re h; simp only [conj_re, neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsum_c := (Complex.hasSum_polygamma le_rfl hz_ne).map (starRingEnd ℂ) Complex.continuous_conj
  exact (Complex.hasSum_polygamma le_rfl hzc_ne).unique (hsum_c.congr_fun fun k ↦ by simp)

private lemma integral_pearsonIVArctanMeasure_eq {a s : ℝ} (f : ℝ → ℝ) :
    ∫ y, f y ∂pearsonIVArctanMeasure a s = ∫ y, pearsonIVArctanPDFReal a s y * f y := by
  have hpdf : pearsonIVArctanPDF a s =
      fun y ↦ ENNReal.ofReal (pearsonIVArctanPDFReal a s y) :=
    funext (pearsonIVArctanPDF_apply a s)
  rw [pearsonIVArctanMeasure_def, hpdf]
  simpa only [smul_eq_mul] using TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_pearsonIVArctanPDFReal a s).aemeasurable
    (ae_of_all _ (pearsonIVArctanPDFReal_nonneg a s)) f

private lemma integrable_id_sq_pearsonIVArctanMeasure {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    Integrable (fun y : ℝ ↦ y ^ 2) (pearsonIVArctanMeasure a s) := by
  have : IsProbabilityMeasure (pearsonIVArctanMeasure a s) :=
    isProbabilityMeasure_pearsonIVArctanMeasure ha s
  have hbound : ∀ᵐ y ∂pearsonIVArctanMeasure a s, ‖y ^ 2‖ ≤ (Real.pi / 2) ^ 2 := by
    rw [pearsonIVArctanMeasure_def, show pearsonIVArctanPDF a s =
        fun y ↦ ENNReal.ofReal (pearsonIVArctanPDFReal a s y) from
        funext (pearsonIVArctanPDF_apply a s),
      ae_withDensity_iff (measurable_pearsonIVArctanPDFReal a s |>.ennreal_ofReal)]
    filter_upwards with y hy; by_cases habs : |y| ≤ Real.pi / 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]
      exact sq_le_sq.mpr (by rwa [abs_of_pos (half_pos Real.pi_pos)])
    · exfalso; apply hy; simp [pearsonIVArctanPDFReal_of_notMem s fun h ↦ habs h.2]
  exact Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable ((Real.pi / 2) ^ 2)
    hbound

private lemma trig_integral_eq_inv_const {a : ℝ} (ha : 1 / 2 < a) (t : ℝ) :
    (∫ y in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
      Real.exp (t * y) * (Real.cos y ^ 2) ^ (a - 1)) = (pearsonIVConst a t)⁻¹ := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2),
    integral_exp_mul_cos_sq_rpow ha t]

private lemma integrable_cos_sq_rpow_Ioo {a : ℝ} (ha : 1 / 2 < a) :
    Integrable (fun y : ℝ ↦ (Real.cos y ^ 2) ^ (a - 1))
      (volume.restrict (Set.Ioo (-Real.pi / 2) (Real.pi / 2))) := by
  have hc : 0 < pearsonIVConst a 0 := pearsonIVConst_pos ha 0
  have hint : Integrable (fun y : ℝ ↦ pearsonIVArctanPDFReal a 0 y)
      (volume.restrict (Set.Ioo (-Real.pi / 2) (Real.pi / 2))) :=
    (integrableOn_pearsonIVArctanPDFReal_Ioo ha 0).integrable
  have hcongr : (fun y : ℝ ↦ (pearsonIVConst a 0)⁻¹ * pearsonIVArctanPDFReal a 0 y) =ᵐ[
      volume.restrict (Set.Ioo (-Real.pi / 2) (Real.pi / 2))]
      fun y : ℝ ↦ (Real.cos y ^ 2) ^ (a - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [pearsonIVArctanPDFReal_of_mem ha 0 (abs_le_pi_div_two_of_mem_Ioo hy), zero_mul,
      Real.exp_zero, mul_one, inv_mul_cancel_left₀ hc.ne']
  exact (hint.const_mul (pearsonIVConst a 0)⁻¹).congr hcongr

private lemma hasDerivAt_trig_integral_pow {a : ℝ} (ha : 1 / 2 < a) (n : ℕ) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ y in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
        y ^ n * Real.exp (t * y) * (Real.cos y ^ 2) ^ (a - 1))
      (∫ y in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
        y ^ (n + 1) * Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1)) s := by
  let μ₀ := volume.restrict (Set.Ioo (-Real.pi / 2) (Real.pi / 2))
  let F : ℝ → ℝ → ℝ := fun t y ↦ y ^ n * Real.exp (t * y) * (Real.cos y ^ 2) ^ (a - 1)
  let F' : ℝ → ℝ → ℝ := fun t y ↦ y ^ (n + 1) * Real.exp (t * y) * (Real.cos y ^ 2) ^ (a - 1)
  let C : ℝ := (Real.pi / 2) ^ (n + 1) * Real.exp ((|s| + 1) * (Real.pi / 2))
  have hw := integrable_cos_sq_rpow_Ioo ha
  have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) μ₀ := by fun_prop
  have hF_int : Integrable (F s) μ₀ := by
    refine (hw.const_mul ((Real.pi / 2) ^ n * Real.exp (|s| * (Real.pi / 2)))).mono'
      (hF_meas s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy_abs : |y| ≤ Real.pi / 2 := abs_le_pi_div_two_of_mem_Ioo hy
    have hsy : s * y ≤ |s| * (Real.pi / 2) := (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy_abs (abs_nonneg s)
    have hwn : 0 ≤ (Real.cos y ^ 2) ^ (a - 1) := Real.rpow_nonneg (sq_nonneg _) _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), abs_of_nonneg hwn]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy_abs n)
      (Real.exp_le_exp.mpr hsy) (Real.exp_pos _).le (by positivity)) hwn
  have hbound : ∀ᵐ y ∂μ₀, ∀ t ∈ Metric.ball s 1, ‖F' t y‖ ≤ C * (Real.cos y ^ 2) ^ (a - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy t ht
    have hy_abs : |y| ≤ Real.pi / 2 := abs_le_pi_div_two_of_mem_Ioo hy
    have ht_abs : |t| ≤ |s| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t s]
    have hty : t * y ≤ (|s| + 1) * (Real.pi / 2) := (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul ht_abs hy_abs (abs_nonneg y) (by positivity)
    have hwn : 0 ≤ (Real.cos y ^ 2) ^ (a - 1) := Real.rpow_nonneg (sq_nonneg _) _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), abs_of_nonneg hwn]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy_abs (n + 1))
      (Real.exp_le_exp.mpr hty) (Real.exp_pos _).le (by positivity)) hwn
  have hdiff : ∀ᵐ y ∂μ₀, ∀ t ∈ Metric.ball s 1, HasDerivAt (F · y) (F' t y) t := by
    filter_upwards with y t _
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (u * y)) (y * Real.exp (t * y)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).mul_const y).exp
    refine ((h1.const_mul (y ^ n)).mul_const ((Real.cos y ^ 2) ^ (a - 1))).congr_deriv ?_
    dsimp [F']; rw [pow_succ']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall hF_meas) hF_int (by fun_prop) hbound (hw.const_mul C) hdiff).2

private lemma hasDerivAt_deriv_log_inv_const_via_moments {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    HasDerivAt (deriv fun t : ℝ ↦ Real.log ((pearsonIVConst a t)⁻¹))
      Var[id; pearsonIVArctanMeasure a s] s := by
  let Z : ℝ → ℝ := fun t ↦ ∫ y in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
    Real.exp (t * y) * (Real.cos y ^ 2) ^ (a - 1)
  let Z' : ℝ → ℝ := fun t ↦ ∫ y in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
    y * Real.exp (t * y) * (Real.cos y ^ 2) ^ (a - 1)
  let Z'' : ℝ → ℝ := fun t ↦ ∫ y in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
    y ^ 2 * Real.exp (t * y) * (Real.cos y ^ 2) ^ (a - 1)
  have hZ_eq (t : ℝ) : (pearsonIVConst a t)⁻¹ = Z t := (trig_integral_eq_inv_const ha t).symm
  have hZ_pos (t : ℝ) : 0 < Z t := by rw [← hZ_eq t]; exact inv_pos.mpr (pearsonIVConst_pos ha t)
  have hd1 (t : ℝ) : HasDerivAt Z (Z' t) t := by
    simpa [Z, Z', pow_zero, pow_one, one_mul] using hasDerivAt_trig_integral_pow ha 0 t
  have hd2 : HasDerivAt Z' (Z'' s) s := by
    simpa [Z', Z'', pow_one] using hasDerivAt_trig_integral_pow ha 1 s
  have hlog_deriv (t : ℝ) :
      HasDerivAt (fun u : ℝ ↦ Real.log ((pearsonIVConst a u)⁻¹)) (Z' t / Z t) t :=
    ((hd1 t).log (hZ_pos t).ne').congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ congrArg Real.log (hZ_eq u))
  have hderiv_eq : (deriv fun u : ℝ ↦ Real.log ((pearsonIVConst a u)⁻¹)) = fun t ↦ Z' t / Z t :=
    funext fun t ↦ (hlog_deriv t).deriv
  have hquot : HasDerivAt (fun t ↦ Z' t / Z t) ((Z'' s * Z s - Z' s ^ 2) / Z s ^ 2) s := by
    refine (hd2.div (hd1 s) (hZ_pos s).ne').congr_deriv ?_; ring
  rw [hderiv_eq]; refine hquot.congr_deriv ?_
  have : IsProbabilityMeasure (pearsonIVArctanMeasure a s) :=
    isProbabilityMeasure_pearsonIVArctanMeasure ha s
  have hmem : MemLp id 2 (pearsonIVArctanMeasure a s) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_id_sq_pearsonIVArctanMeasure ha s)
  rw [variance_eq_sub hmem]
  have hmoment (g : ℝ → ℝ) :
      (∫ y, g y ∂pearsonIVArctanMeasure a s) = pearsonIVConst a s *
        ∫ y in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
          g y * Real.exp (s * y) * (Real.cos y ^ 2) ^ (a - 1) := by
    have hae : (fun y ↦ (Set.Ioo (-Real.pi / 2) (Real.pi / 2)).indicator
        (fun t ↦ pearsonIVArctanPDFReal a s t * g t) y) =ᵐ[volume]
        fun y ↦ pearsonIVArctanPDFReal a s y * g y := by
      filter_upwards [indicator_Ioo_pearsonIVArctanPDFReal_ae a s] with y hy
      by_cases hyI : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)
      · simp [hyI]
      · simp [hyI, ← hy]
    rw [integral_pearsonIVArctanMeasure_eq, ← MeasureTheory.integral_congr_ae hae,
      MeasureTheory.integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [pearsonIVArctanPDFReal_of_mem ha s (abs_le_pi_div_two_of_mem_Ioo hy)]
    ring
  have he1 : (pearsonIVArctanMeasure a s)[id] = Z' s / Z s := by
    change ∫ y, id y ∂pearsonIVArctanMeasure a s = _
    rw [hmoment id]
    change pearsonIVConst a s * Z' s = Z' s / Z s
    rw [← hZ_eq s, div_inv_eq_mul, mul_comm]
  have he2 : (pearsonIVArctanMeasure a s)[id ^ 2] = Z'' s / Z s := by
    change ∫ y, y ^ 2 ∂pearsonIVArctanMeasure a s = _
    rw [hmoment (· ^ 2)]
    change pearsonIVConst a s * Z'' s = Z'' s / Z s
    rw [← hZ_eq s, div_inv_eq_mul, mul_comm]
  rw [he1, he2]
  field_simp [(hZ_pos s).ne']

private lemma hasDerivAt_deriv_log_inv_const_via_polygamma {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    HasDerivAt (deriv fun t : ℝ ↦ Real.log ((pearsonIVConst a t)⁻¹))
      ((1 / 2 : ℝ) * (Complex.polygamma 1 ((a : ℂ) - (s / 2 : ℝ) * Complex.I)).re) s := by
  have ha0 : 0 < a := by linarith
  let z : ℝ → ℂ := fun t ↦ (a : ℂ) - (t / 2 : ℝ) * Complex.I
  have hz_slit (t : ℝ) : z t ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [z, ha0]))
  have hz_ne (t : ℝ) (m : ℕ) : z t ≠ -m := fun h ↦ by
    have := congrArg Complex.re h
    simp only [z, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, sub_zero, neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hz_deriv (t : ℝ) : HasDerivAt z (-(Complex.I / 2)) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ ((u / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) t :=
      ((hasDerivAt_id t).div_const 2).ofReal_comp
    exact ((h1.mul_const Complex.I).const_sub (a : ℂ)).congr_deriv (by push_cast; ring)
  let c₀ : ℝ := Real.log (Real.pi * Real.Gamma (2 * a - 1) / 4 ^ (a - 1))
  have hlog_eq (t : ℝ) : Real.log ((pearsonIVConst a t)⁻¹) =
      c₀ - 2 * (TauCeti.logGamma (z t)).re := by
    rw [pearsonIVConst_of_gt ha, inv_div]
    have hGne : Complex.Gamma (z t) ≠ 0 := Complex.Gamma_ne_zero (hz_ne t)
    have hnorm : 0 < ‖Complex.Gamma (z t)‖ := norm_pos_iff.mpr hGne
    have hden : 0 < Real.pi * Real.Gamma (2 * a - 1) / 4 ^ (a - 1) := by
      have hG : 0 < Real.Gamma (2 * a - 1) := Real.Gamma_pos_of_pos (by linarith)
      positivity [Real.pi_pos]
    have hinv_eq : Real.pi * Real.Gamma (2 * a - 1) / (4 ^ (a - 1) * ‖Complex.Gamma (z t)‖ ^ 2) =
        (Real.pi * Real.Gamma (2 * a - 1) / 4 ^ (a - 1)) / ‖Complex.Gamma (z t)‖ ^ 2 := by ring
    rw [hinv_eq, Real.log_div hden.ne' (pow_ne_zero 2 hnorm.ne'), Real.log_pow, Nat.cast_ofNat,
      ← TauCeti.logGamma_re (hz_slit t)]
  have hlg_deriv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ (TauCeti.logGamma (z u)).re)
      ((-(Complex.I / 2) * Complex.digamma (z t)).re) t := by
    have hlg : HasDerivAt TauCeti.logGamma (Complex.digamma (z t)) (z t) := by
      have hd := (TauCeti.differentiableOn_logGamma.differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds (hz_slit t))).hasDerivAt
      rwa [TauCeti.deriv_logGamma (hz_slit t)] at hd
    have hcomp : HasDerivAt (fun u : ℝ ↦ TauCeti.logGamma (z u))
        (-(Complex.I / 2) * Complex.digamma (z t)) t := by
      simpa only [Function.comp_def, smul_eq_mul] using hlg.scomp t (hz_deriv t)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  have hfirst (t : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.log ((pearsonIVConst a u)⁻¹))
      (-2 * (-(Complex.I / 2) * Complex.digamma (z t)).re) t :=
    ((((hlg_deriv t).const_mul 2).const_sub c₀).congr_of_eventuallyEq
      (Eventually.of_forall hlog_eq)).congr_deriv (by ring)
  have hderiv_eq : (deriv fun u : ℝ ↦ Real.log ((pearsonIVConst a u)⁻¹)) =
      fun t ↦ -2 * (-(Complex.I / 2) * Complex.digamma (z t)).re :=
    funext fun t ↦ (hfirst t).deriv
  have hdig : HasDerivAt Complex.digamma (Complex.polygamma 1 (z s)) (z s) := by
    simpa only [Complex.polygamma_zero] using Complex.hasDerivAt_polygamma 0 (hz_ne s)
  have hcomp2 : HasDerivAt (fun u : ℝ ↦ Complex.digamma (z u))
      (-(Complex.I / 2) * Complex.polygamma 1 (z s)) s := by
    simpa only [Function.comp_def, smul_eq_mul] using hdig.scomp s (hz_deriv s)
  have hsecond : HasDerivAt (fun t ↦ -2 * (-(Complex.I / 2) * Complex.digamma (z t)).re)
      (-2 * (-(Complex.I / 2) * (-(Complex.I / 2) * Complex.polygamma 1 (z s))).re) s :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (hcomp2.const_mul (-(Complex.I / 2)))).const_mul (-2)
  rw [hderiv_eq]
  refine hsecond.congr_deriv ?_
  have hsq : -(Complex.I / 2) * (-(Complex.I / 2) * Complex.polygamma 1 (z s)) =
      ((-(1 / 4 : ℝ) : ℝ) : ℂ) * Complex.polygamma 1 (z s) := by
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination Complex.polygamma 1 (z s) / 4 * this
  rw [hsq, Complex.re_ofReal_mul]
  ring

/-- Exact trigamma variance formula for the arctan-transformed Pearson Type IV distribution
(`1 / 2 < a`). -/
theorem variance_id_pearsonIVArctanMeasure_eq_add_conj {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    ((Var[id; pearsonIVArctanMeasure a s] : ℝ) : ℂ) =
      (Complex.polygamma 1 ((a : ℂ) + (s / 2 : ℝ) * Complex.I) +
        Complex.polygamma 1 ((a : ℂ) - (s / 2 : ℝ) * Complex.I)) / 4 := by
  have hvar : Var[id; pearsonIVArctanMeasure a s] =
      (1 / 2 : ℝ) * (Complex.polygamma 1 ((a : ℂ) - (s / 2 : ℝ) * Complex.I)).re :=
    (hasDerivAt_deriv_log_inv_const_via_moments ha s).unique
      (hasDerivAt_deriv_log_inv_const_via_polygamma ha s)
  have ha0 : 0 < a := by linarith
  set z : ℂ := (a : ℂ) - (s / 2 : ℝ) * Complex.I
  have hconj_z : starRingEnd ℂ z = (a : ℂ) + (s / 2 : ℝ) * Complex.I := by
    simp only [z, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hconj_pg := polygamma_one_conj (z := z) (by simp [z, ha0])
  rw [hconj_z] at hconj_pg
  rw [hvar, hconj_pg]
  apply Complex.ext <;> simp; ring

private lemma tsum_of_norm_sum_range_le {f : ℕ → ℂ} {L : ℂ} {C : ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) atTop (𝓝 L))
    (hbound : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖f k‖ ≤ C) :
    ∑' k : ℕ, f k = L ∧ ‖∑' k : ℕ, f k‖ ≤ C := by
  have hsum_norm : Summable (fun k : ℕ ↦ ‖f k‖) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hbound
  have hsum : Summable f := hsum_norm.of_norm
  have hL : ∑' k : ℕ, f k = L := tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim
  exact ⟨hL, (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_of_sum_range_le hbound)⟩

private lemma complex_add_nat_ne_zero {a : ℝ} (ha : 0 < a) (b : ℝ) (k : ℕ) :
    (a : ℂ) + (b : ℝ) * Complex.I + k ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, add_zero, natCast_re, zero_re] at this
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma sum_range_inv_sq_step (z : ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / (z + k) ^ 2 + 1 / (z + (k + 1 : ℕ)) ^ 2) =
      2 * (∑ k ∈ Finset.range N, 1 / (z + k) ^ 2) - 1 / z ^ 2 + 1 / (z + N) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast; ring

private lemma tendsto_inv_add_nat_complex {a : ℝ} (_ha : 0 < a) (b : ℝ) :
    Tendsto (fun N : ℕ ↦ (((a : ℂ) + (b : ℝ) * Complex.I) + N)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv]
  refine tendsto_inv_atTop_zero.comp ?_
  refine tendsto_atTop_mono (fun N : ℕ ↦ ?_)
    (tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop)
  have := Complex.re_le_norm (((a : ℂ) + (b : ℝ) * Complex.I) + N)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, add_zero, natCast_re] at this
  linarith

private lemma tendsto_sum_range_polygamma_one {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, 1 / (((a : ℂ) + (b : ℝ) * Complex.I) + k) ^ 2)
      atTop (𝓝 (Complex.polygamma 1 ((a : ℂ) + (b : ℝ) * Complex.I))) :=
  ((Complex.hasSum_polygamma (z := (a : ℂ) + (b : ℝ) * Complex.I) le_rfl fun m hm ↦
    complex_add_nat_ne_zero ha b m (by linear_combination hm)).congr_fun fun k ↦ by
      rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.factorial_one, Nat.cast_one, neg_one_sq, one_mul,
        add_comm (k : ℂ)]).tendsto_sum_nat

private lemma norm_sq_add_nat_complex (a b : ℝ) (k : ℕ) :
    ‖((a : ℂ) + (b : ℝ) * Complex.I) + k‖ ^ 2 = (a + k) ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, add_zero, natCast_re, add_im, mul_im, natCast_im]
  ring

private lemma polygamma_one_order1_approx {a : ℝ} (ha : 1 / 2 < a) (b : ℝ) :
    let z : ℂ := (a : ℂ) + (b : ℝ) * Complex.I
    ∃ R : ℂ, Complex.polygamma 1 z = 1 / z + 1 / (2 * z ^ 2) + R ∧
      ‖R‖ ≤ 1 / (4 * (a ^ 2 + b ^ 2)) := by
  intro z
  have ha0 : 0 < a := by linarith
  have hz_ne := complex_add_nat_ne_zero ha0 b
  let R₁ : ℕ → ℂ := fun k ↦ 1 / (2 * (z + k) ^ 2 * (z + (k + 1 : ℕ)) ^ 2)
  have hid (N : ℕ) :
      ∑ k ∈ Finset.range N, R₁ k =
        (∑ k ∈ Finset.range N, 1 / (z + k) ^ 2) - 1 / (2 * z ^ 2) + 1 / (2 * (z + N) ^ 2) -
          (1 / z - 1 / (z + N)) := by
    have hterm (k : ℕ) : R₁ k =
        (1 / 2 : ℂ) * (1 / (z + k) ^ 2 + 1 / (z + (k + 1 : ℕ)) ^ 2) -
          (1 / (z + k) - 1 / (z + (k + 1 : ℕ))) := by
      dsimp only [R₁]
      have h1 : z + (k : ℂ) ≠ 0 := hz_ne k
      have h2 : z + ((k + 1 : ℕ) : ℂ) ≠ 0 := hz_ne (k + 1)
      have hstep : z + ((k + 1 : ℕ) : ℂ) = z + k + 1 := by push_cast; ring
      rw [hstep] at h2 ⊢; field_simp [h1, h2]; ring
    have htel : ∑ k ∈ Finset.range N, 1 / (z + k) -
        ∑ k ∈ Finset.range N, 1 / (z + (k + 1 : ℕ)) = 1 / z - 1 / (z + N) := by
      rw [← Finset.sum_sub_distrib]
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] using
        Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (z + k)) N
    have hz0 : z ≠ 0 := by simpa using hz_ne 0
    have hzN : z + N ≠ 0 := hz_ne N
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_range_inv_sq_step z N]
    rw [htel]; field_simp [hz0, hzN]
  have hinv_tend := tendsto_inv_add_nat_complex ha0 b
  have hS_tend := tendsto_sum_range_polygamma_one ha0 b
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, R₁ k) atTop
      (𝓝 (Complex.polygamma 1 z - 1 / (2 * z ^ 2) - 1 / z)) := by
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.range N, 1 / (z + k) ^ 2) - 1 / (2 * z ^ 2) + 1 / (2 * (z + N) ^ 2) -
          (1 / z - 1 / (z + N))) atTop
        (𝓝 (Complex.polygamma 1 z - 1 / (2 * z ^ 2) + 0 - (1 / z - 0))) := by
      refine (((hS_tend.sub tendsto_const_nhds).add ?_).sub (tendsto_const_nhds.sub ?_))
      · simpa using ((hinv_tend.pow 2).const_mul (1 / 2 : ℂ)).congr fun N ↦ by
          rw [← inv_pow]; ring
      · exact hinv_tend.congr fun N ↦ by rw [one_div]
    simp only [add_zero, sub_zero] at hlim_rhs
    exact hlim_rhs.congr (fun N ↦ (hid N).symm)
  let r : ℕ → ℝ := fun k ↦ (a + k) ^ 2 + b ^ 2
  have hr_pos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hnorm_bound (N : ℕ) : ∑ k ∈ Finset.range N, ‖R₁ k‖ ≤ 1 / (4 * (a ^ 2 + b ^ 2)) := by
    have hle (k : ℕ) : ‖R₁ k‖ ≤ (1 / 4 : ℝ) * (1 / r k - 1 / r (k + 1)) := by
      dsimp only [R₁]
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow,
        norm_sq_add_nat_complex a b k, norm_sq_add_nat_complex a b (k + 1)]
      have hdiff : r (k + 1) - r k = 2 * (a + k) + 1 := by dsimp [r]; push_cast; ring
      have h2ak : (2 : ℝ) ≤ 2 * (a + k) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hrk : 0 < r k := hr_pos k; have hrk1 : 0 < r (k + 1) := hr_pos (k + 1)
      change 1 / (2 * r k * r (k + 1)) ≤ (1 / 4 : ℝ) * (1 / r k - 1 / r (k + 1))
      rw [div_sub_div _ _ hrk.ne' hrk1.ne', one_mul, mul_one, hdiff, mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hrk hrk1]
    have htel : ∑ k ∈ Finset.range N, (1 / r k - 1 / r (k + 1)) = 1 / r 0 - 1 / r N := by
      simpa only [Nat.cast_add, Nat.cast_one] using Finset.sum_range_sub' (fun k : ℕ ↦ 1 / r k) N
    calc ∑ k ∈ Finset.range N, ‖R₁ k‖
        ≤ ∑ k ∈ Finset.range N, (1 / 4 : ℝ) * (1 / r k - 1 / r (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ hle k
      _ = (1 / 4 : ℝ) * (1 / r 0 - 1 / r N) := by rw [← Finset.mul_sum, htel]
      _ ≤ (1 / 4 : ℝ) * (1 / r 0) := by
        gcongr; exact sub_le_self _ (one_div_nonneg.mpr (hr_pos N).le)
      _ = 1 / (4 * (a ^ 2 + b ^ 2)) := by simp [r]; ring
  obtain ⟨heq, hnorm_tsum⟩ := tsum_of_norm_sum_range_le hlim hnorm_bound
  exact ⟨∑' k : ℕ, R₁ k, by linear_combination -heq, hnorm_tsum⟩

private lemma polygamma_one_order2_approx {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    let z : ℂ := (a : ℂ) + (b : ℝ) * Complex.I
    ∃ R : ℂ, Complex.polygamma 1 z = 1 / z + 1 / (2 * z ^ 2) + 1 / (6 * z ^ 3) - R ∧
      ‖R‖ ≤ 1 / (18 * (a ^ 2 + b ^ 2) ^ 2) := by
  intro z; have ha0 : 0 < a := by linarith
  have hz_ne := complex_add_nat_ne_zero ha0 b
  let R₂ : ℕ → ℂ := fun k ↦ 1 / (6 * (z + k) ^ 3 * (z + (k + 1 : ℕ)) ^ 3)
  have hid (N : ℕ) : ∑ k ∈ Finset.range N, (-R₂ k) =
      (∑ k ∈ Finset.range N, 1 / (z + k) ^ 2) - 1 / (2 * z ^ 2) + 1 / (2 * (z + N) ^ 2) -
        (1 / z - 1 / (z + N)) - (1 / 6 : ℂ) * (1 / z ^ 3 - 1 / (z + N) ^ 3) := by
    have hterm (k : ℕ) : -R₂ k =
        (1 / 2 : ℂ) * (1 / (z + k) ^ 2 + 1 / (z + (k + 1 : ℕ)) ^ 2) -
          (1 / (z + k) - 1 / (z + (k + 1 : ℕ))) -
          (1 / 6 : ℂ) * (1 / (z + k) ^ 3 - 1 / (z + (k + 1 : ℕ)) ^ 3) := by
      dsimp only [R₂]
      have h1 : z + (k : ℂ) ≠ 0 := hz_ne k; have h2 : z + ((k + 1 : ℕ) : ℂ) ≠ 0 := hz_ne (k + 1)
      have hstep : z + ((k + 1 : ℕ) : ℂ) = z + k + 1 := by push_cast; ring
      rw [hstep] at h2 ⊢; field_simp [h1, h2]; ring
    have htel1 : ∑ k ∈ Finset.range N, 1 / (z + k) -
        ∑ k ∈ Finset.range N, 1 / (z + (k + 1 : ℕ)) = 1 / z - 1 / (z + N) := by
      rw [← Finset.sum_sub_distrib]
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] using
        Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (z + k)) N
    have htel3 : ∑ k ∈ Finset.range N, (1 / (z + k) ^ 3 - 1 / (z + (k + 1 : ℕ)) ^ 3) =
        1 / z ^ 3 - 1 / (z + N) ^ 3 := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] using
        Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (z + k) ^ 3) N
    have hz0 : z ≠ 0 := by simpa using hz_ne 0
    have hzN : z + N ≠ 0 := hz_ne N
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_range_inv_sq_step z N]
    rw [htel1, htel3]; field_simp [hz0, hzN]
  have hinv_tend := tendsto_inv_add_nat_complex ha0 b
  have hS_tend := tendsto_sum_range_polygamma_one ha0 b
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-R₂ k)) atTop
      (𝓝 (Complex.polygamma 1 z - 1 / (2 * z ^ 2) - 1 / z - 1 / (6 * z ^ 3))) := by
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.range N, 1 / (z + k) ^ 2) - 1 / (2 * z ^ 2) + 1 / (2 * (z + N) ^ 2) -
          (1 / z - 1 / (z + N)) - (1 / 6 : ℂ) * (1 / z ^ 3 - 1 / (z + N) ^ 3)) atTop
        (𝓝 (Complex.polygamma 1 z - 1 / (2 * z ^ 2) + 0 - (1 / z - 0) -
          (1 / 6 : ℂ) * (1 / z ^ 3 - 0))) := by
      refine ((((hS_tend.sub tendsto_const_nhds).add ?_).sub
        (tendsto_const_nhds.sub ?_)).sub ((tendsto_const_nhds.sub ?_).const_mul (1 / 6 : ℂ)))
      · simpa using ((hinv_tend.pow 2).const_mul (1 / 2 : ℂ)).congr fun N ↦ by
          rw [← inv_pow]; ring
      · exact hinv_tend.congr fun N ↦ by rw [one_div]
      · simpa using (hinv_tend.pow 3).congr fun N ↦ by rw [← inv_pow]
    have hz0 : z ≠ 0 := by simpa using hz_ne 0
    have hlim_eq : Complex.polygamma 1 z - 1 / (2 * z ^ 2) + 0 - (1 / z - 0) -
        (1 / 6 : ℂ) * (1 / z ^ 3 - 0) =
        Complex.polygamma 1 z - 1 / (2 * z ^ 2) - 1 / z - 1 / (6 * z ^ 3) := by
      field_simp [hz0]; ring
    rw [hlim_eq] at hlim_rhs; exact hlim_rhs.congr (fun N ↦ (hid N).symm)
  let r : ℕ → ℝ := fun k ↦ (a + k) ^ 2 + b ^ 2
  have hr_pos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hnorm_bound (N : ℕ) : ∑ k ∈ Finset.range N, ‖-R₂ k‖ ≤ 1 / (18 * (a ^ 2 + b ^ 2) ^ 2) := by
    have hle (k : ℕ) : ‖-R₂ k‖ ≤ (1 / 18 : ℝ) * (1 / r k ^ 2 - 1 / r (k + 1) ^ 2) := by
      rw [norm_neg]; dsimp only [R₂]
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow]
      have hrk_le : ‖z + k‖ ≤ ‖z + (k + 1 : ℕ)‖ := (sq_le_sq₀ (norm_nonneg _)
        (norm_nonneg _)).mp (by
          rw [norm_sq_add_nat_complex, norm_sq_add_nat_complex]; push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have hpow_le : r k ^ 2 * r (k + 1) ≤ ‖z + k‖ ^ 3 * ‖z + (k + 1 : ℕ)‖ ^ 3 := by
        dsimp only [r]; rw [← norm_sq_add_nat_complex a b k, ← norm_sq_add_nat_complex a b (k + 1)]
        have : 0 ≤ ‖z + k‖ ^ 3 * ‖z + (k + 1 : ℕ)‖ ^ 2 := by positivity
        nlinarith [show ‖z + k‖ ^ 4 * ‖z + (k + 1 : ℕ)‖ ^ 2 ≤
          ‖z + k‖ ^ 3 * ‖z + (k + 1 : ℕ)‖ ^ 3 by nlinarith]
      have hrk : 0 < r k := hr_pos k; have hrk1 : 0 < r (k + 1) := hr_pos (k + 1)
      have hdiff : r (k + 1) - r k = 2 * (a + k) + 1 := by dsimp [r]; push_cast; ring
      have h3 : 3 * r (k + 1) ≤ (r (k + 1) - r k) * (r (k + 1) + r k) := by
        rw [hdiff]; have h2ak : 3 ≤ 2 * (a + k) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [hrk.le, hrk1.le]
      have hsub : 3 / (r k ^ 2 * r (k + 1)) ≤ 1 / r k ^ 2 - 1 / r (k + 1) ^ 2 := by
        rw [div_sub_div _ _ (pow_ne_zero 2 hrk.ne') (pow_ne_zero 2 hrk1.ne'), one_mul, mul_one,
          show r (k + 1) ^ 2 - r k ^ 2 = (r (k + 1) - r k) * (r (k + 1) + r k) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ r k ^ 2 * r (k + 1))]
      refine (one_div_le_one_div_of_le (by positivity) (by linarith) :
        1 / (6 * ‖z + k‖ ^ 3 * ‖z + (k + 1 : ℕ)‖ ^ 3) ≤ 1 / (6 * (r k ^ 2 * r (k + 1)))).trans ?_
      linarith [show 1 / (6 * (r k ^ 2 * r (k + 1))) = (1 / 18 : ℝ) * (3 / (r k ^ 2 * r (k + 1)))
        by field_simp [hrk.ne', hrk1.ne']; ring]
    have htel : ∑ k ∈ Finset.range N, (1 / r k ^ 2 - 1 / r (k + 1) ^ 2) =
      1 / r 0 ^ 2 - 1 / r N ^ 2 :=
      by simpa only [Nat.cast_add, Nat.cast_one] using
        Finset.sum_range_sub' (fun k : ℕ ↦ 1 / r k ^ 2) N
    calc ∑ k ∈ Finset.range N, ‖-R₂ k‖
        ≤ ∑ k ∈ Finset.range N, (1 / 18 : ℝ) * (1 / r k ^ 2 - 1 / r (k + 1) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hle k
      _ = (1 / 18 : ℝ) * (1 / r 0 ^ 2 - 1 / r N ^ 2) := by rw [← Finset.mul_sum, htel]
      _ ≤ (1 / 18 : ℝ) * (1 / r 0 ^ 2) := by
        gcongr; exact sub_le_self _ (one_div_nonneg.mpr (sq_nonneg _))
      _ = 1 / (18 * (a ^ 2 + b ^ 2) ^ 2) := by simp [r]; ring
  obtain ⟨heq, hnorm_tsum⟩ := tsum_of_norm_sum_range_le hlim hnorm_bound
  refine ⟨∑' k : ℕ, R₂ k, ?_, by simpa only [tsum_neg, norm_neg] using hnorm_tsum⟩
  have heq' : -(∑' k : ℕ, R₂ k) =
    Complex.polygamma 1 z - 1 / (2 * z ^ 2) - 1 / z - 1 / (6 * z ^ 3) :=
    by simpa only [tsum_neg] using heq
  linear_combination -heq'

private lemma variance_eq_half_re_polygamma_one {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    Var[id; pearsonIVArctanMeasure a s] =
      (1 / 2 : ℝ) * (Complex.polygamma 1 ((a : ℂ) + (s / 2 : ℝ) * Complex.I)).re := by
  have ha0 : 0 < a := by linarith
  have hvar := congrArg Complex.re (variance_id_pearsonIVArctanMeasure_eq_add_conj ha s)
  have hconj_z : (a : ℂ) - (s / 2 : ℝ) * Complex.I =
      starRingEnd ℂ ((a : ℂ) + (s / 2 : ℝ) * Complex.I) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [Complex.ofReal_re] at hvar; rw [hvar, hconj_z, polygamma_one_conj (by simp [ha0])]
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.conj_re]; ring

private lemma re_inv_z_add (a b : ℝ) :
    ((1 : ℂ) / ((a : ℂ) + (b : ℝ) * Complex.I)).re = a / (a ^ 2 + b ^ 2) := by
  have hz : (a : ℂ) + (b : ℝ) * Complex.I = ⟨a, b⟩ := by apply Complex.ext <;> simp
  rw [hz, one_div, Complex.inv_re, Complex.normSq_mk]; ring

private lemma re_inv_two_z_sq (a b : ℝ) :
    ((1 : ℂ) / (2 * ((a : ℂ) + (b : ℝ) * Complex.I) ^ 2)).re =
      (a ^ 2 - b ^ 2) / (2 * (a ^ 2 + b ^ 2) ^ 2) := by
  have hz : (a : ℂ) + (b : ℝ) * Complex.I = ⟨a, b⟩ := by apply Complex.ext <;> simp
  rw [hz, show (2 : ℂ) = ⟨2, 0⟩ from by apply Complex.ext <;> simp, one_div, Complex.inv_re]
  simp only [sq, Complex.normSq_mul, Complex.normSq_mk, Complex.mul_re, Complex.mul_im]
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    simp [ha0, hb0]
  · have hpos : 0 < a * a + b * b := by
      have : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      linarith [show a * a = a ^ 2 by ring, show b * b = b ^ 2 by ring]
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring

private lemma re_inv_six_z_cube (a b : ℝ) :
    ((1 : ℂ) / (6 * ((a : ℂ) + (b : ℝ) * Complex.I) ^ 3)).re =
      (a ^ 3 - 3 * a * b ^ 2) / (6 * (a ^ 2 + b ^ 2) ^ 3) := by
  have hz : (a : ℂ) + (b : ℝ) * Complex.I = ⟨a, b⟩ := by apply Complex.ext <;> simp
  rw [hz, show (6 : ℂ) = ⟨6, 0⟩ from by apply Complex.ext <;> simp, one_div, Complex.inv_re]
  simp only [pow_three, sq, Complex.normSq_mul, Complex.normSq_mk, Complex.mul_re, Complex.mul_im]
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    simp [ha0, hb0]
  · have hpos : 0 < a * a + b * b := by
      have : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      linarith [show a * a = a ^ 2 by ring, show b * b = b ^ 2 by ring]
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring

/-- Upper bound on the variance of `pearsonIVArctanMeasure a s` for `1 / 2 < a`:
`Var[id; pearsonIVArctanMeasure a s] ≤ 2 * (a + 1) / (s ^ 2 + 4 * a ^ 2)`. -/
theorem variance_id_pearsonIVArctanMeasure_le {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    Var[id; pearsonIVArctanMeasure a s] ≤ 2 * (a + 1) / (s ^ 2 + 4 * a ^ 2) := by
  set b : ℝ := s / 2; obtain ⟨R, hpg, hR⟩ := polygamma_one_order1_approx ha b
  rw [variance_eq_half_re_polygamma_one ha s]
  have hre := congrArg Complex.re hpg; simp only [Complex.add_re] at hre
  rw [re_inv_z_add a b, re_inv_two_z_sq a b] at hre; have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  have hR_re : R.re ≤ 1 / (4 * (a ^ 2 + b ^ 2)) := (Complex.re_le_norm R).trans hR
  have hterm2 : (a ^ 2 - b ^ 2) / (2 * (a ^ 2 + b ^ 2) ^ 2) ≤ 1 / (2 * (a ^ 2 + b ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg b]
  have hsum_eq : a / (a ^ 2 + b ^ 2) + 1 / (2 * (a ^ 2 + b ^ 2)) + 1 / (4 * (a ^ 2 + b ^ 2)) =
      (a + 3 / 4) / (a ^ 2 + b ^ 2) := by field_simp [hden.ne']; ring
  have hpg_le : (Complex.polygamma 1 ((a : ℂ) + (b : ℝ) * Complex.I)).re ≤
      (a + 1) / (a ^ 2 + b ^ 2) :=
    (show (Complex.polygamma 1 ((a : ℂ) + (b : ℝ) * Complex.I)).re ≤
      a / (a ^ 2 + b ^ 2) + 1 / (2 * (a ^ 2 + b ^ 2)) + 1 / (4 * (a ^ 2 + b ^ 2)) by linarith).trans
      (hsum_eq.symm ▸ by gcongr; norm_num)
  have hhalf : (1 / 2 : ℝ) * ((a + 1) / (a ^ 2 + b ^ 2)) =
      2 * (a + 1) / (s ^ 2 + 4 * a ^ 2) := by dsimp [b]; field_simp; ring
  linarith [mul_le_mul_of_nonneg_left hpg_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Lower bound on the variance of `pearsonIVArctanMeasure a s` for `1 ≤ a`:
`(2 * a - 1) / (s ^ 2 + 4 * a ^ 2) ≤ Var[id; pearsonIVArctanMeasure a s]`. -/
theorem le_variance_id_pearsonIVArctanMeasure {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    (2 * a - 1) / (s ^ 2 + 4 * a ^ 2) ≤ Var[id; pearsonIVArctanMeasure a s] := by
  have ha0 : 1 / 2 < a := by linarith
  set b : ℝ := s / 2
  obtain ⟨R, hpg, hR⟩ :=
    polygamma_one_order2_approx ha b; rw [variance_eq_half_re_polygamma_one ha0 s]
  have hre := congrArg Complex.re hpg; simp only [Complex.sub_re, Complex.add_re] at hre
  rw [re_inv_z_add a b, re_inv_two_z_sq a b, re_inv_six_z_cube a b] at hre
  have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  have hR_re : R.re ≤ 1 / (18 * (a ^ 2 + b ^ 2) ^ 2) := (Complex.re_le_norm R).trans hR
  have hmain : a ^ 2 / (2 * (a ^ 2 + b ^ 2) ^ 2) ≤
      a / (a ^ 2 + b ^ 2) + (a ^ 2 - b ^ 2) / (2 * (a ^ 2 + b ^ 2) ^ 2) +
        (a ^ 3 - 3 * a * b ^ 2) / (6 * (a ^ 2 + b ^ 2) ^ 3) - (a - 1 / 2) / (a ^ 2 + b ^ 2) := by
    have hpoly : 3 * a ^ 2 * (a ^ 2 + b ^ 2) ≤
        6 * a * (a ^ 2 + b ^ 2) ^ 2 + 3 * (a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2) +
          (a ^ 3 - 3 * a * b ^ 2) - 6 * (a - 1 / 2) * (a ^ 2 + b ^ 2) ^ 2 := by
      have ha_sq : 1 ≤ a ^ 2 := by nlinarith
      nlinarith [sq_nonneg b, mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg b)]
    rw [show a / (a ^ 2 + b ^ 2) + (a ^ 2 - b ^ 2) / (2 * (a ^ 2 + b ^ 2) ^ 2) +
        (a ^ 3 - 3 * a * b ^ 2) / (6 * (a ^ 2 + b ^ 2) ^ 3) - (a - 1 / 2) / (a ^ 2 + b ^ 2) =
        (6 * a * (a ^ 2 + b ^ 2) ^ 2 + 3 * (a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2) +
          (a ^ 3 - 3 * a * b ^ 2) - 6 * (a - 1 / 2) * (a ^ 2 + b ^ 2) ^ 2) /
          (6 * (a ^ 2 + b ^ 2) ^ 3) by field_simp [hden.ne']; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hpoly, hden]
  have h18 : 1 / (18 * (a ^ 2 + b ^ 2) ^ 2) ≤ a ^ 2 / (2 * (a ^ 2 + b ^ 2) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ha_sq : 1 ≤ a ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hden]
  have hpg_ge : (a - 1 / 2) / (a ^ 2 + b ^ 2) ≤
      (Complex.polygamma 1 ((a : ℂ) + (b : ℝ) * Complex.I)).re := by linarith
  have hhalf : (1 / 2 : ℝ) * ((a - 1 / 2) / (a ^ 2 + b ^ 2)) =
      (2 * a - 1) / (s ^ 2 + 4 * a ^ 2) := by dsimp [b]; field_simp; ring
  linarith [mul_le_mul_of_nonneg_left hpg_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Sharp lower bound on the variance of `pearsonIVArctanMeasure a s` when `1 ≤ a` and
`|s| ≤ a / 2`: `2 * a / (s ^ 2 + 4 * a ^ 2) ≤ Var[id; pearsonIVArctanMeasure a s]`. -/
theorem two_mul_div_le_variance_id_pearsonIVArctanMeasure {a : ℝ} (ha : 1 ≤ a) {s : ℝ}
    (hs : |s| ≤ a / 2) :
    2 * a / (s ^ 2 + 4 * a ^ 2) ≤ Var[id; pearsonIVArctanMeasure a s] := by
  have ha0 : 1 / 2 < a := by linarith
  set b : ℝ := s / 2
  have hb : |b| ≤ a / 4 := by dsimp [b]; rw [abs_div, abs_two]; linarith
  have hb2 : b ^ 2 ≤ a ^ 2 / 16 := by rw [← sq_abs b]; nlinarith [abs_nonneg b]
  obtain ⟨R, hpg, hR⟩ :=
    polygamma_one_order2_approx ha b; rw [variance_eq_half_re_polygamma_one ha0 s]
  have hre := congrArg Complex.re hpg; simp only [Complex.sub_re, Complex.add_re] at hre
  rw [re_inv_z_add a b, re_inv_two_z_sq a b, re_inv_six_z_cube a b] at hre
  have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  have hR_re : R.re ≤ 1 / (18 * (a ^ 2 + b ^ 2) ^ 2) := (Complex.re_le_norm R).trans hR
  have h3_nn : 0 ≤ (a ^ 3 - 3 * a * b ^ 2) / (6 * (a ^ 2 + b ^ 2) ^ 3) :=
    div_nonneg (by nlinarith) (by positivity)
  have h2_ge : 1 / (18 * (a ^ 2 + b ^ 2) ^ 2) ≤ (a ^ 2 - b ^ 2) / (2 * (a ^ 2 + b ^ 2) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ha_sq : 1 ≤ a ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hden]
  have hpg_ge : a / (a ^ 2 + b ^ 2) ≤
      (Complex.polygamma 1 ((a : ℂ) + (b : ℝ) * Complex.I)).re := by linarith
  have hhalf : (1 / 2 : ℝ) * (a / (a ^ 2 + b ^ 2)) = 2 * a / (s ^ 2 + 4 * a ^ 2) := by
    dsimp [b]; field_simp; ring
  linarith [mul_le_mul_of_nonneg_left hpg_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Strict failure of the small-skewness lower bound at `(a, s) = (1, 2)`. -/
theorem variance_id_pearsonIVArctanMeasure_one_two_lt :
    Var[id; pearsonIVArctanMeasure 1 2] < 2 * 1 / (2 ^ 2 + 4 * 1 ^ 2) := by
  have ha0 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨R, hpg, hR⟩ := polygamma_one_order2_approx (le_refl 1) 1
  rw [variance_eq_half_re_polygamma_one ha0 2]
  have hre := congrArg Complex.re hpg
  simp only [Complex.sub_re, Complex.add_re] at hre
  rw [re_inv_z_add 1 1, re_inv_two_z_sq 1 1, re_inv_six_z_cube 1 1] at hre
  have hR_neg : -R.re ≤ 1 / 72 := by
    have := neg_le_abs R.re; have := (Complex.abs_re_le_norm R).trans hR
    norm_num at this; linarith
  have hpg_lt : (Complex.polygamma 1 ((1 : ℂ) + (1 : ℝ) * Complex.I)).re < 1 / 2 := by
    simp only [Complex.ofReal_one, one_mul] at hre ⊢; rw [hre]; norm_num; linarith
  rw [show (2 / 2 : ℝ) = 1 by norm_num]; norm_num at hpg_lt ⊢; linarith

/-! ### 4. Skewed Cauchy Quantile Map and Exact Law -/

/-- The quantile function of the arctan-transformed skewed Cauchy distribution (`a = 1`):
`π * (u - 1 / 2)` when `s = 0`, and `log (u * exp (s * π / 2) + (1 - u) * exp (-s * π / 2)) / s`
when `s ≠ 0`. -/
def skewedCauchyQuantile (s u : ℝ) : ℝ :=
  if s = 0 then Real.pi * (u - 1 / 2)
  else Real.log (u * Real.exp (s * Real.pi / 2) + (1 - u) * Real.exp (-s * Real.pi / 2)) / s

/-- Definitional unfolding of `skewedCauchyQuantile`. -/
theorem skewedCauchyQuantile_def (s u : ℝ) :
    skewedCauchyQuantile s u =
      if s = 0 then Real.pi * (u - 1 / 2)
      else Real.log (u * Real.exp (s * Real.pi / 2) + (1 - u) * Real.exp (-s * Real.pi / 2)) /
        s := by unfold skewedCauchyQuantile; rfl

private lemma measurable_skewedCauchyQuantile (s : ℝ) : Measurable (skewedCauchyQuantile s) := by
  have hfn : skewedCauchyQuantile s = fun u ↦ if s = 0 then Real.pi * (u - 1 / 2)
      else Real.log (u * Real.exp (s * Real.pi / 2) + (1 - u) * Real.exp (-s * Real.pi / 2)) /
        s := funext (skewedCauchyQuantile_def s)
  rw [hfn]; by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]; fun_prop
  · simp only [hs, ↓reduceIte]
    exact (((measurable_id.mul_const _).add
      ((measurable_const.sub measurable_id).mul_const _)).log).div_const s

private lemma measurable_tan : Measurable Real.tan :=
  (funext Real.tan_eq_sin_div_cos : Real.tan = fun y ↦ Real.sin y / Real.cos y) ▸ by fun_prop

private lemma map_tan_pearsonIVArctanMeasure {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    (pearsonIVArctanMeasure a s).map Real.tan = pearsonIVMeasure a s := by
  rw [← map_arctan_pearsonIVMeasure ha s,
    Measure.map_map measurable_tan Real.continuous_arctan.measurable,
    show Real.tan ∘ Real.arctan = id from funext Real.tan_arctan, Measure.map_id]

private lemma map_skewedCauchyQuantile_uniform {s : ℝ} (hs : 0 ≤ s) :
    (TauCeti.Probability.uniformMeasure 0 1).map (skewedCauchyQuantile s) =
      pearsonIVArctanMeasure 1 s := by
  have hIoc_eq_Ioo (a b : ℝ) (S : Set ℝ) :
      volume (S ∩ Set.Ioc a b) = volume (S ∩ Set.Ioo a b) := by
    refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))
    calc volume (S ∩ Set.Ioc a b) ≤ volume (S ∩ Set.Ioo a b ∪ ({b} : Set ℝ)) :=
          measure_mono fun x ⟨hxS, hx1, hx2⟩ ↦ (eq_or_lt_of_le hx2).elim
            (fun h ↦ Or.inr h) (fun h ↦ Or.inl ⟨hxS, hx1, h⟩)
      _ ≤ volume (S ∩ Set.Ioo a b) + volume ({b} : Set ℝ) := measure_union_le _ _
      _ = volume (S ∩ Set.Ioo a b) := by simp
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hq : skewedCauchyQuantile 0 =
        fun u : ℝ ↦ (-Real.pi / 2) + (Real.pi / 2 - -Real.pi / 2) * u := by
      ext u; rw [skewedCauchyQuantile_def]; simp; ring
    rw [hq, TauCeti.Probability.map_uniformMeasure_affine (by linarith [Real.pi_pos])]
    refine Measure.ext fun A hA ↦ ?_
    rw [TauCeti.Probability.uniformMeasure_apply, pearsonIVArctanMeasure_def,
      withDensity_apply _ hA, hIoc_eq_Ioo]
    have hconst : pearsonIVConst 1 0 = Real.pi⁻¹ := by simp [pearsonIVConst_one_left]
    have hpi : Real.pi / 2 - -Real.pi / 2 = Real.pi := by ring
    rw [hpi, ← ENNReal.ofReal_inv_of_pos Real.pi_pos,
      ← setLIntegral_pearsonIVArctanPDF_inter_Ioo 1 0 hA]
    have hS : MeasurableSet (A ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :=
      hA.inter measurableSet_Ioo
    have hrhs : ∫⁻ y in A ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2), pearsonIVArctanPDF 1 0 y =
        ∫⁻ _ in A ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2), ENNReal.ofReal Real.pi⁻¹ :=
      setLIntegral_congr_fun hS fun y hy ↦ by
        rw [pearsonIVArctanPDF_apply, pearsonIVArctanPDFReal_of_mem (by norm_num) 0
          (abs_le_pi_div_two_of_mem_Ioo hy.2), hconst, zero_mul, Real.exp_zero, sub_self,
          Real.rpow_zero, mul_one, mul_one]
    rw [hrhs, setLIntegral_const, mul_comm]
  · refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply (measurable_skewedCauchyQuantile s) hE,
      TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
      hIoc_eq_Ioo, pearsonIVArctanMeasure_def, withDensity_apply _ hE]
    set A : ℝ := Real.exp (-s * Real.pi / 2); set B : ℝ := Real.exp (s * Real.pi / 2)
    have hAB : 0 < B - A := sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos]))
    have hA_pos : 0 < A := Real.exp_pos _
    let q_inv : ℝ → ℝ := fun y ↦ (Real.exp (s * y) - A) / (B - A)
    have hpre : (skewedCauchyQuantile s) ⁻¹' E ∩ Set.Ioo 0 1 =
        q_inv '' (E ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioo, mem_image]; constructor
      · rintro ⟨huE, hu0, hu1⟩; refine ⟨skewedCauchyQuantile s u, ⟨huE, ?_, ?_⟩, ?_⟩
        · rw [skewedCauchyQuantile_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos.ne',
            lt_div_iff₀ hs_pos]
          have hlog := Real.log_lt_log hA_pos (by nlinarith : A < u * B + (1 - u) * A)
          rw [Real.log_exp] at hlog; linarith
        · rw [skewedCauchyQuantile_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos.ne',
            div_lt_iff₀ hs_pos]
          have hlog := Real.log_lt_log (by nlinarith : 0 < u * B + (1 - u) * A)
            (by nlinarith : u * B + (1 - u) * A < B)
          rw [Real.log_exp] at hlog; linarith
        · rw [skewedCauchyQuantile_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos.ne']
          have hAB_eq : u * Real.exp (s * Real.pi / 2) + (1 - u) * Real.exp (-s * Real.pi / 2) =
              u * B + (1 - u) * A := rfl
          dsimp [q_inv]; rw [mul_div_cancel₀ _ hs_pos.ne', hAB_eq, Real.exp_log (by nlinarith)]
          field_simp [hAB.ne']; ring
      · rintro ⟨y, ⟨hyE, hy1, hy2⟩, rfl⟩
        have hy_gt : A < Real.exp (s * y) := Real.exp_lt_exp.mpr (by nlinarith)
        have hy_lt : Real.exp (s * y) < B := Real.exp_lt_exp.mpr (by nlinarith)
        have hq_eq : skewedCauchyQuantile s (q_inv y) = y := by
          rw [skewedCauchyQuantile_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos.ne']
          have hid : q_inv y * B + (1 - q_inv y) * A = Real.exp (s * y) := by
            dsimp [q_inv]; field_simp [hAB.ne']; ring
          rw [hid, Real.log_exp]; field_simp [hs_pos.ne']
        exact ⟨by simpa only [hq_eq] using hyE, div_pos (sub_pos.mpr hy_gt) hAB,
          by rw [div_lt_one hAB]; linarith⟩
    have hS : MeasurableSet (E ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :=
      hE.inter measurableSet_Ioo
    have hderiv : ∀ y ∈ E ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
        HasDerivWithinAt q_inv (s * Real.exp (s * y) / (B - A))
          (E ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) y := fun y _ ↦
      (((by simpa [mul_comm] using (((hasDerivAt_id y).const_mul s).exp).sub_const A) :
        HasDerivAt (fun t : ℝ ↦ Real.exp (s * t) - A) _ y).div_const (B - A)).hasDerivWithinAt
    have hinj : InjOn q_inv (E ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := fun x _ y _ hxy ↦ by
      dsimp [q_inv] at hxy
      have hexp : Real.exp (s * x) = Real.exp (s * y) := by
        have := congrArg (· * (B - A)) hxy; simp only [div_mul_cancel₀ _ hAB.ne'] at this; linarith
      exact mul_left_cancel₀ hs_pos.ne' (Real.exp_injective hexp)
    have hsub := lintegral_image_eq_lintegral_abs_deriv_mul hS hderiv hinj (fun _ ↦ 1)
    rw [hpre, ← setLIntegral_one, hsub]
    have hconst1 : pearsonIVConst 1 s = s / (B - A) := by
      rw [pearsonIVConst_one_left s, ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos.ne']
      congr 1; dsimp [A, B]; ring_nf
    have hcongr : ∫⁻ y in E ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
          ENNReal.ofReal |s * Real.exp (s * y) / (B - A)| * 1 =
        ∫⁻ y in E ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2), pearsonIVArctanPDF 1 s y :=
      setLIntegral_congr_fun hS fun y hy ↦ by
        rw [mul_one, abs_of_pos (by positivity), pearsonIVArctanPDF_apply,
          pearsonIVArctanPDFReal_of_mem (by norm_num) s (abs_le_pi_div_two_of_mem_Ioo hy.2),
          sub_self, Real.rpow_zero, mul_one, hconst1]; congr 1; ring
    rw [hcongr, setLIntegral_pearsonIVArctanPDF_inter_Ioo 1 s hE]

/-- Exact simulation of `pearsonIVMeasure 1 s` (`0 ≤ s`) by applying `Real.tan` to
`skewedCauchyQuantile s (U ω)` for `U ~ Uniform(0, 1)`. -/
theorem hasLaw_tan_skewedCauchyQuantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.tan (skewedCauchyQuantile s (U ω))) (pearsonIVMeasure 1 s) P :=
  HasLaw.fun_comp ⟨measurable_tan.aemeasurable, map_tan_pearsonIVArctanMeasure (by norm_num) s⟩
    (HasLaw.comp ⟨(measurable_skewedCauchyQuantile s).aemeasurable,
      map_skewedCauchyQuantile_uniform hs⟩ hU)

/-- Exact simulation of the standard Cauchy specialization `pearsonIVMeasure 1 0` by
`Real.tan (Real.pi * (U ω - 1 / 2))` for `U ~ Uniform(0, 1)`. -/
theorem hasLaw_tan_pi_mul_sub_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.tan (Real.pi * (U ω - 1 / 2))) (pearsonIVMeasure 1 0) P := by
  simpa only [skewedCauchyQuantile_def, ↓reduceIte] using
    hasLaw_tan_skewedCauchyQuantile le_rfl hU

end

end

end ProbabilityTheory
