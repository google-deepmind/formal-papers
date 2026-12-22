module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Difference and Absolute Spacing of Independent Uniform Random Variables

This module formalizes the signed difference distribution (the symmetric tent distribution on
`[-1, 1]`) and the absolute spacing distribution (the right-triangular distribution on `[0, 1]`)
for two independent standard uniform random variables `X, Y ~ U(0, 1)`, proved from first
principles under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.uniformMeasure_zero_one_eq_restrict_Icc_zero_one`,
  `ProbabilityTheory.isUniform_Icc_zero_one_iff_hasLaw_uniformMeasure`: equivalence between
  `pdf.IsUniform X (Set.Icc 0 1) P` and `HasLaw X (TauCeti.Probability.uniformMeasure 0 1) P`.
- `ProbabilityTheory.tentDiffPdf`, `ProbabilityTheory.tentDiffMeasure`: symmetric tent density
  `f_Z(z) = max (1 - |z|) 0` and probability measure on `ℝ`.
- `ProbabilityTheory.tentDiffPdf_eq_convolution`: exact self-convolution identity for `1_{[0, 1]}`.
- `ProbabilityTheory.triangularSpacingPdf`, `ProbabilityTheory.triangularSpacingMeasure`:
  right-triangular density `f_R(r) = 2 (1 - r) 1_{[0, 1]}(r)` and probability measure on `ℝ`.
- `ProbabilityTheory.integral_id_triangularSpacingMeasure`,
  `ProbabilityTheory.integral_sq_triangularSpacingMeasure`,
  `ProbabilityTheory.variance_id_triangularSpacingMeasure`: mean `1 / 3`, second moment `1 / 6`,
  and variance `1 / 18` of the triangular spacing distribution.
- `ProbabilityTheory.map_sub_uniformProd_eq_tentDiffMeasure`,
  `ProbabilityTheory.hasLaw_sub_uniform_tentDiff`,
  `ProbabilityTheory.map_abs_tentDiffMeasure_eq_triangularSpacingMeasure`,
  `ProbabilityTheory.map_abs_sub_uniformProd_eq_triangularSpacingMeasure`,
  `ProbabilityTheory.hasLaw_abs_sub_uniform_triangularSpacing`,
  `ProbabilityTheory.expectation_abs_sub_uniform`,
  `ProbabilityTheory.variance_abs_sub_uniform`: pushforward laws, expectation, and variance for
  differences of independent `U(0, 1)` random variables.

## References

* Zheng Cao, Benjamin Lu Davis, Wanchaloem Wunkaew, Xinyu Chang, *Elevator Optimization:
  Application of Spatial Process and Gibbs Random Field Approaches for Dumbwaiter Modeling and
  Multi-Dumbwaiter Systems*, arXiv:2209.12401 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Interval

namespace ProbabilityTheory

/-! ### Canonical Uniform Measure on `[0, 1]` -/

/-- Canonical uniform measure `TauCeti.Probability.uniformMeasure 0 1` agrees with Lebesgue
measure restricted to `[0, 1]`. -/
theorem uniformMeasure_zero_one_eq_restrict_Icc_zero_one :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- A real random variable `X` is uniform on `[0, 1]` under `P` if and only if it has law
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem isUniform_Icc_zero_one_iff_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} :
    pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P ↔
      HasLaw X (TauCeti.Probability.uniformMeasure 0 1) P := by
  unfold pdf.IsUniform
  have hcond : ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1) =
      TauCeti.Probability.uniformMeasure 0 1 := by
    rw [uniformMeasure_zero_one_eq_restrict_Icc_zero_one]
    ext s hs
    rw [ProbabilityTheory.cond_apply measurableSet_Icc, Measure.restrict_apply hs, Set.inter_comm]
    simp [Real.volume_Icc]
  rw [hcond]

/-! ### Symmetric Tent Distribution for Signed Uniform Differences -/

/-- Symmetric tent (triangular) probability density `f_Z(z) = max (1 - |z|) 0` on `[-1, 1]`,
describing the difference of two independent `U(0, 1)` random variables. -/
@[expose] noncomputable def tentDiffPdf (z : ℝ) : ℝ :=
  max (1 - |z|) 0

/-- Definitional unfolding of `tentDiffPdf`. -/
theorem tentDiffPdf_def : tentDiffPdf = fun z : ℝ ↦ max (1 - |z|) 0 := rfl

/-- Pointwise evaluation of `tentDiffPdf`. -/
@[simp]
theorem tentDiffPdf_apply (z : ℝ) : tentDiffPdf z = max (1 - |z|) 0 := rfl

/-- `tentDiffPdf` is everywhere nonnegative. -/
theorem tentDiffPdf_nonneg (z : ℝ) : 0 ≤ tentDiffPdf z :=
  le_max_right _ _

/-- `tentDiffPdf` is Borel measurable. -/
@[fun_prop]
theorem measurable_tentDiffPdf : Measurable tentDiffPdf := by
  rw [tentDiffPdf_def]
  fun_prop

private theorem tentDiffPdf_neg (z : ℝ) : tentDiffPdf (-z) = tentDiffPdf z := by
  simp [tentDiffPdf, abs_neg]

private theorem tentDiffPdf_eq_indicator (z : ℝ) :
    tentDiffPdf z = (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ 1 - |t|) z := by
  by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
  · simp [tentDiffPdf, Set.indicator, hz, sub_nonneg.mpr (abs_le.mpr hz)]
  · have hgt : 1 < |z| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hlt | hgt
      · linarith [neg_abs_le z]
      · exact lt_of_lt_of_le hgt (le_abs_self z)
    simp [tentDiffPdf, Set.indicator, hz, le_of_lt (sub_neg.mpr hgt)]

private theorem integral_Icc_eq_interval_of_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} :
    (∫ x in Set.Icc a b, f x) = ∫ x in a..b, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- `tentDiffPdf` is Lebesgue integrable on `ℝ`. -/
theorem integrable_tentDiffPdf : Integrable tentDiffPdf volume := by
  have hfun : tentDiffPdf = (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ 1 - |t|) :=
    funext tentDiffPdf_eq_indicator
  rw [hfun, integrable_indicator_iff measurableSet_Icc]
  exact Continuous.integrableOn_Icc (by fun_prop)

/-- Total integral of `tentDiffPdf` over `ℝ` is `1`. -/
theorem integral_tentDiffPdf : ∫ z : ℝ, tentDiffPdf z = 1 := by
  simp_rw [tentDiffPdf_eq_indicator]
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    integral_Icc_eq_interval_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) (-1) 0)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hleft : (∫ z in (-1 : ℝ)..0, (1 - |z|)) = 1 / 2 := by
    have hcongr : ∀ z ∈ Set.uIoc (-1 : ℝ) 0, (1 - |z|) = 1 + z := by
      intro z hz
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hz
      rw [abs_of_nonpos hz.2]
      ring
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr)]
    have hderiv : ∀ z ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun t : ℝ ↦ t + (1 / 2 : ℝ) * t ^ 2) (1 + z) z := by
      intro z _
      have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 z := hasDerivAt_id z
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2)
          ((1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * z ^ (2 - 1))) z := (hasDerivAt_pow 2 z).const_mul _
      convert h1.add h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) (-1) 0)]
    norm_num
  have hright : (∫ z in (0 : ℝ)..1, (1 - |z|)) = 1 / 2 := by
    have hcongr : ∀ z ∈ Set.uIoc (0 : ℝ) 1, (1 - |z|) = 1 - z := by
      intro z hz
      rw [Set.uIoc_of_le zero_le_one] at hz
      rw [abs_of_nonneg (le_of_lt hz.1)]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr)]
    have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t - (1 / 2 : ℝ) * t ^ 2) (1 - z) z := by
      intro z _
      have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 z := hasDerivAt_id z
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2)
          ((1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * z ^ (2 - 1))) z := (hasDerivAt_pow 2 z).const_mul _
      convert h1.sub h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  rw [hleft, hright]
  norm_num

private theorem indicator_Icc_mul_shift (z x : ℝ) :
    (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x *
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x - z) =
      (Set.Icc (max 0 z) (min 1 (z + 1))).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx1 : x ∈ Set.Icc (0 : ℝ) 1
  · by_cases hx2 : x - z ∈ Set.Icc (0 : ℝ) 1
    · have hx3 : x ∈ Set.Icc (max 0 z) (min 1 (z + 1)) := by
        simp only [Set.mem_Icc, max_le_iff, le_min_iff]
        exact ⟨⟨hx1.1, by linarith [hx2.1]⟩, hx1.2, by linarith [hx2.2]⟩
      simp [Set.indicator, hx1, hx2, hx3]
    · have hx3 : x ∉ Set.Icc (max 0 z) (min 1 (z + 1)) := by
        simp only [Set.mem_Icc, max_le_iff, le_min_iff, not_and_or, not_le] at hx2 ⊢
        rcases hx2 with hlt | hgt
        · exact Or.inl (Or.inr (by linarith))
        · exact Or.inr (Or.inr (by linarith))
      simp [Set.indicator, hx1, hx2, hx3]
  · have hx3 : x ∉ Set.Icc (max 0 z) (min 1 (z + 1)) := by
      simp only [Set.mem_Icc, max_le_iff, le_min_iff, not_and_or, not_le] at hx1 ⊢
      rcases hx1 with hlt | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inr (Or.inl hgt)
    simp [Set.indicator, hx1, hx3]

private theorem max_min_sub_max_eq_tent (z : ℝ) :
    max (min 1 (z + 1) - max 0 z) 0 = max (1 - |z|) 0 := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz, max_eq_right hz, min_eq_left (by linarith)]
  · rw [abs_of_nonpos hz, max_eq_left hz, min_eq_right (by linarith)]
    ring_nf

private theorem toReal_ofReal_eq_max_zero (x : ℝ) :
    (ENNReal.ofReal x).toReal = max x 0 := by
  rcases le_total 0 x with hx | hx
  · rw [ENNReal.toReal_ofReal hx, max_eq_left hx]
  · rw [ENNReal.ofReal_of_nonpos hx, ENNReal.toReal_zero, max_eq_right hx]

/-- `tentDiffPdf z` equals the self-convolution of the unit-interval indicator `1_{[0, 1]}`:
`∫ x : ℝ, 1_{[0, 1]}(x) * 1_{[0, 1]}(x - z) = tentDiffPdf z`. -/
theorem tentDiffPdf_eq_convolution (z : ℝ) :
    (∫ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x *
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x - z)) = tentDiffPdf z := by
  simp_rw [indicator_Icc_mul_shift]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    Measure.real, Real.volume_Icc, smul_eq_mul, mul_one, toReal_ofReal_eq_max_zero]
  exact max_min_sub_max_eq_tent z

/-- Probability measure on `ℝ` with symmetric tent density `f_Z(z) = max (1 - |z|) 0`. -/
@[expose] noncomputable def tentDiffMeasure : Measure ℝ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (tentDiffPdf z)

/-- Definitional unfolding of `tentDiffMeasure`. -/
theorem tentDiffMeasure_def :
    tentDiffMeasure = volume.withDensity fun z ↦ ENNReal.ofReal (tentDiffPdf z) := rfl

/-- `tentDiffMeasure` has total mass `1`. -/
theorem tentDiffMeasure_univ : tentDiffMeasure Set.univ = 1 := by
  rw [tentDiffMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_tentDiffPdf
      (ae_of_all _ tentDiffPdf_nonneg),
    integral_tentDiffPdf, ENNReal.ofReal_one]

noncomputable instance isProbabilityMeasure_tentDiffMeasure :
    IsProbabilityMeasure tentDiffMeasure :=
  ⟨tentDiffMeasure_univ⟩

/-! ### Right-Triangular Distribution for Absolute Uniform Spacings -/

/-- Right-triangular probability density `f_R(r) = 2 (1 - r) 1_{[0, 1]}(r)` of the absolute
spacing `|Y - X|` between two independent `U(0, 1)` random variables. -/
@[expose] noncomputable def triangularSpacingPdf (r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ 1 then 2 * (1 - r) else 0

/-- Definitional unfolding of `triangularSpacingPdf`. -/
theorem triangularSpacingPdf_def :
    triangularSpacingPdf = fun r : ℝ ↦ if 0 ≤ r ∧ r ≤ 1 then 2 * (1 - r) else 0 := rfl

/-- Pointwise evaluation of `triangularSpacingPdf`. -/
@[simp]
theorem triangularSpacingPdf_apply (r : ℝ) :
    triangularSpacingPdf r = if 0 ≤ r ∧ r ≤ 1 then 2 * (1 - r) else 0 := rfl

/-- `triangularSpacingPdf` is everywhere nonnegative. -/
theorem triangularSpacingPdf_nonneg (r : ℝ) : 0 ≤ triangularSpacingPdf r := by
  rw [triangularSpacingPdf_apply]
  split_ifs with h
  · linarith [h.2]
  · exact le_rfl

/-- `triangularSpacingPdf` is Borel measurable. -/
@[fun_prop]
theorem measurable_triangularSpacingPdf : Measurable triangularSpacingPdf := by
  rw [triangularSpacingPdf_def]
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

/-- Indicator representation `triangularSpacingPdf r = 1_{[0, 1]}(r) * 2 (1 - r)`. -/
theorem triangularSpacingPdf_eq_indicator (r : ℝ) :
    triangularSpacingPdf r = (Set.Icc (0 : ℝ) 1).indicator (fun t ↦ 2 * (1 - t)) r := by
  simp [triangularSpacingPdf, Set.indicator]

/-- `triangularSpacingPdf` is Lebesgue integrable on `ℝ`. -/
theorem integrable_triangularSpacingPdf : Integrable triangularSpacingPdf volume := by
  have hfun : triangularSpacingPdf = (Set.Icc (0 : ℝ) 1).indicator (fun t ↦ 2 * (1 - t)) :=
    funext triangularSpacingPdf_eq_indicator
  rw [hfun, integrable_indicator_iff measurableSet_Icc]
  exact Continuous.integrableOn_Icc (by fun_prop)

/-- Total integral of `triangularSpacingPdf` over `ℝ` is `1`. -/
theorem integral_triangularSpacingPdf : ∫ r : ℝ, triangularSpacingPdf r = 1 := by
  simp_rw [triangularSpacingPdf_eq_indicator]
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    integral_Icc_eq_interval_of_le zero_le_one]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 2 * t - t ^ 2) (2 * (1 - x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) x := (hasDerivAt_id x).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (((2 : ℕ) : ℝ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    convert h1.sub h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

/-- Probability measure on `ℝ` with right-triangular density `f_R(r) = 2 (1 - r) 1_{[0, 1]}(r)`. -/
@[expose] noncomputable def triangularSpacingMeasure : Measure ℝ :=
  volume.withDensity fun r ↦ ENNReal.ofReal (triangularSpacingPdf r)

/-- Definitional unfolding of `triangularSpacingMeasure`. -/
theorem triangularSpacingMeasure_def :
    triangularSpacingMeasure =
      volume.withDensity fun r ↦ ENNReal.ofReal (triangularSpacingPdf r) := rfl

/-- `triangularSpacingMeasure` has total mass `1`. -/
theorem triangularSpacingMeasure_univ : triangularSpacingMeasure Set.univ = 1 := by
  rw [triangularSpacingMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_triangularSpacingPdf
      (ae_of_all _ triangularSpacingPdf_nonneg),
    integral_triangularSpacingPdf, ENNReal.ofReal_one]

noncomputable instance isProbabilityMeasure_triangularSpacingMeasure :
    IsProbabilityMeasure triangularSpacingMeasure :=
  ⟨triangularSpacingMeasure_univ⟩

/-! ### Moments and Variance of the Triangular Spacing Distribution -/

/-- First moment of `triangularSpacingMeasure`: `∫ r, r ∂triangularSpacingMeasure = 1 / 3`. -/
theorem integral_id_triangularSpacingMeasure :
    ∫ r : ℝ, r ∂triangularSpacingMeasure = 1 / 3 := by
  rw [triangularSpacingMeasure, integral_withDensity_eq_integral_toReal_smul
    measurable_triangularSpacingPdf.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew : (fun r : ℝ ↦ (ENNReal.ofReal (triangularSpacingPdf r)).toReal • r) =
      (Set.Icc (0 : ℝ) 1).indicator (fun t : ℝ ↦ t * (2 * (1 - t))) := by
    ext r
    rw [ENNReal.toReal_ofReal (triangularSpacingPdf_nonneg r), triangularSpacingPdf_eq_indicator]
    by_cases hr : r ∈ Set.Icc (0 : ℝ) 1 <;> simp [hr, smul_eq_mul, mul_comm]
  rw [hrew, MeasureTheory.integral_indicator measurableSet_Icc,
    integral_Icc_eq_interval_of_le zero_le_one]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ 2 - (2 / 3 : ℝ) * t ^ 3) (x * (2 * (1 - x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (((2 : ℕ) : ℝ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * t ^ 3)
        ((2 / 3 : ℝ) * (((3 : ℕ) : ℝ) * x ^ (3 - 1))) x := (hasDerivAt_pow 3 x).const_mul _
    convert h1.sub h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

/-- Second moment of `triangularSpacingMeasure`: `∫ r, r^2 ∂triangularSpacingMeasure = 1 / 6`. -/
theorem integral_sq_triangularSpacingMeasure :
    ∫ r : ℝ, r ^ 2 ∂triangularSpacingMeasure = 1 / 6 := by
  rw [triangularSpacingMeasure, integral_withDensity_eq_integral_toReal_smul
    measurable_triangularSpacingPdf.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew : (fun r : ℝ ↦ (ENNReal.ofReal (triangularSpacingPdf r)).toReal • r ^ 2) =
      (Set.Icc (0 : ℝ) 1).indicator (fun t : ℝ ↦ t ^ 2 * (2 * (1 - t))) := by
    ext r
    rw [ENNReal.toReal_ofReal (triangularSpacingPdf_nonneg r), triangularSpacingPdf_eq_indicator]
    by_cases hr : r ∈ Set.Icc (0 : ℝ) 1 <;> simp [hr, smul_eq_mul, mul_comm]
  rw [hrew, MeasureTheory.integral_indicator measurableSet_Icc,
    integral_Icc_eq_interval_of_le zero_le_one]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * t ^ 3 - (1 / 2 : ℝ) * t ^ 4)
        (x ^ 2 * (2 * (1 - x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * t ^ 3)
        ((2 / 3 : ℝ) * (((3 : ℕ) : ℝ) * x ^ (3 - 1))) x := (hasDerivAt_pow 3 x).const_mul _
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 4)
        ((1 / 2 : ℝ) * (((4 : ℕ) : ℝ) * x ^ (4 - 1))) x := (hasDerivAt_pow 4 x).const_mul _
    convert h1.sub h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

/-- The identity function on `ℝ` belongs to `L²(triangularSpacingMeasure)`. -/
theorem memLp_two_id_triangularSpacingMeasure :
    MemLp (id : ℝ → ℝ) 2 triangularSpacingMeasure := by
  refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr ?_
  rw [triangularSpacingMeasure, integrable_withDensity_iff
    measurable_triangularSpacingPdf.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew : (fun r : ℝ ↦ (id r) ^ 2 * (ENNReal.ofReal (triangularSpacingPdf r)).toReal) =
      (Set.Icc (0 : ℝ) 1).indicator (fun t : ℝ ↦ t ^ 2 * (2 * (1 - t))) := by
    ext r
    rw [ENNReal.toReal_ofReal (triangularSpacingPdf_nonneg r), triangularSpacingPdf_eq_indicator]
    by_cases hr : r ∈ Set.Icc (0 : ℝ) 1 <;> simp [hr]
  rw [hrew, integrable_indicator_iff measurableSet_Icc]
  exact Continuous.integrableOn_Icc (by fun_prop)

/-- Variance of `triangularSpacingMeasure`: `Var[id; triangularSpacingMeasure] = 1 / 18`. -/
theorem variance_id_triangularSpacingMeasure :
    Var[id; triangularSpacingMeasure] = 1 / 18 := by
  rw [variance_eq_sub memLp_two_id_triangularSpacingMeasure]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_sq_triangularSpacingMeasure, integral_id_triangularSpacingMeasure]
  norm_num

/-! ### Pushforward Laws for Independent Uniform Differences and Spacings -/

private theorem lintegral_indicator_Icc_mul_shift (z : ℝ) :
    (∫⁻ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + z)) =
      ENNReal.ofReal (tentDiffPdf z) := by
  have hint : Integrable (fun x : ℝ ↦
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x *
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x - (-z))) volume := by
    simp_rw [indicator_Icc_mul_shift]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hnonneg : 0 ≤ᵐ[volume] fun x : ℝ ↦
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x *
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x - (-z)) :=
    ae_of_all _ fun _ ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hrew : (fun x : ℝ ↦ (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + z)) =
      fun x : ℝ ↦ ENNReal.ofReal
        ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x *
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x - (-z))) := by
    ext x
    by_cases hx1 : x ∈ Set.Icc (0 : ℝ) 1 <;> by_cases hx2 : x + z ∈ Set.Icc (0 : ℝ) 1 <;>
      simp [Set.indicator, hx1, hx2, sub_neg_eq_add]
  rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    tentDiffPdf_eq_convolution (-z), tentDiffPdf_neg]

/-- Pushforward of `(TauCeti.Probability.uniformMeasure 0 1).prod
(TauCeti.Probability.uniformMeasure 0 1)` under `(x, y) ↦ y - x` equals `tentDiffMeasure`. -/
theorem map_sub_uniformProd_eq_tentDiffMeasure :
    ((TauCeti.Probability.uniformMeasure 0 1).prod
      (TauCeti.Probability.uniformMeasure 0 1)).map (fun p : ℝ × ℝ ↦ p.2 - p.1) =
      tentDiffMeasure := by
  ext A hA
  have hsub_meas : Measurable (fun p : ℝ × ℝ ↦ p.2 - p.1) := by fun_prop
  rw [Measure.map_apply hsub_meas hA]
  have hind_pre : ((fun p : ℝ × ℝ ↦ p.2 - p.1) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) =
      fun p : ℝ × ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 - p.1) := by
    ext p; by_cases hp : p.2 - p.1 ∈ A <;> simp [hp]
  let μ₀ := TauCeti.Probability.uniformMeasure 0 1
  have h1 : (μ₀.prod μ₀) ((fun p : ℝ × ℝ ↦ p.2 - p.1) ⁻¹' A) =
      ∫⁻ p : ℝ × ℝ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 - p.1) ∂(μ₀.prod μ₀) := by
    rw [← one_mul ((μ₀.prod μ₀) _), ← lintegral_indicator_const (hsub_meas hA) 1, hind_pre]
  have hm_prod : Measurable (fun p : ℝ × ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 - p.1)) :=
    (measurable_const.indicator hA).comp hsub_meas
  rw [h1, lintegral_prod _ hm_prod.aemeasurable]
  have hinner : ∀ x : ℝ,
      (∫⁻ y : ℝ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y - x) ∂μ₀) =
        ∫⁻ z : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + z) *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
    intro x
    rw [show μ₀ = volume.restrict (Set.Icc (0 : ℝ) 1) from
      uniformMeasure_zero_one_eq_restrict_Icc_zero_one, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_add_right_eq_self (μ := volume)
        (fun y : ℝ ↦ (Set.Icc (0 : ℝ) 1).indicator
          (fun t ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t - x)) y) x]
    congr 1 with z
    by_cases hz2 : z ∈ A <;> simp [Set.indicator, hz2, add_comm]
  simp_rw [hinner]
  rw [show μ₀ = volume.restrict (Set.Icc (0 : ℝ) 1) from
    uniformMeasure_zero_one_eq_restrict_Icc_zero_one, ← lintegral_indicator measurableSet_Icc]
  have houter_rew : (fun x : ℝ ↦ (Set.Icc (0 : ℝ) 1).indicator
      (fun t ↦ ∫⁻ z : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (t + z) *
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) x) =
      fun x : ℝ ↦ ∫⁻ z : ℝ,
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
          ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + z) *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [Set.indicator, hx]
  simp_rw [houter_rew]
  have hm_pair : Measurable (fun p : ℝ × ℝ ↦
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
        ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2) *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2)) :=
    ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
      (((measurable_const.indicator measurableSet_Icc).comp
        (measurable_fst.add measurable_snd)).mul
        ((measurable_const.indicator hA).comp measurable_snd))
  rw [(lintegral_prod _ hm_pair.aemeasurable).symm.trans
    (lintegral_prod_symm _ hm_pair.aemeasurable)]
  have hfactor : ∀ z : ℝ, (∫⁻ x : ℝ,
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
        ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + z) *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z)) =
      ENNReal.ofReal (tentDiffPdf z) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
    intro z
    have hassoc : (fun x : ℝ ↦
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
          ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + z) *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z)) =
        fun x : ℝ ↦
          ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
            (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + z)) *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by ext x; ring
    have hm_xz : Measurable (fun x : ℝ ↦
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + z)) :=
      (measurable_const.indicator measurableSet_Icc).mul
        ((measurable_const.indicator measurableSet_Icc).comp (measurable_id.add_const z))
    rw [hassoc, lintegral_mul_const _ hm_xz, lintegral_indicator_Icc_mul_shift z]
  simp_rw [hfactor]
  rw [tentDiffMeasure, withDensity_apply _ hA, ← lintegral_indicator hA]
  congr 1 with z; by_cases hz : z ∈ A <;> simp [Set.indicator, hz]

/-- If `X` and `Y` are independent `U(0, 1)` random variables on `(Ω, P)`, then `Y - X` has law
`tentDiffMeasure`. -/
theorem hasLaw_sub_uniform_tentDiff {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P)
    (hY : pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P)
    (hXY : X ⟂ᵢ[P] Y) :
    HasLaw (fun ω ↦ Y ω - X ω) tentDiffMeasure P := by
  rw [isUniform_Icc_zero_one_iff_hasLaw_uniformMeasure] at hX hY
  have hprod := hXY.hasLaw_prod hX hY
  have hsub_meas : Measurable (fun p : ℝ × ℝ ↦ p.2 - p.1) := by fun_prop
  refine ⟨hsub_meas.comp_aemeasurable hprod.aemeasurable, ?_⟩
  rw [show (fun ω ↦ Y ω - X ω) = (fun p : ℝ × ℝ ↦ p.2 - p.1) ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hsub_meas.aemeasurable hprod.aemeasurable,
    hprod.map_eq, map_sub_uniformProd_eq_tentDiffMeasure]

private theorem volume_map_neg : (volume : Measure ℝ).map Neg.neg = volume := by
  have hfin : IsLocallyFiniteMeasure ((volume : Measure ℝ).map Neg.neg) := by
    refine ⟨fun x ↦ ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [Measure.map_apply measurable_neg measurableSet_Ioo]
    have hpre : (Neg.neg ⁻¹' Set.Ioo (x - 1) (x + 1)) = Set.Ioo (-(x + 1)) (-(x - 1)) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    rw [hpre, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
  rw [Measure.map_apply measurable_neg measurableSet_Ioc]
  have hpre : (Neg.neg ⁻¹' Set.Ioc a b) = Set.Ico (-b) (-a) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  rw [hpre, Real.volume_Ico, Real.volume_Ioc]
  ring_nf

private theorem volume_lintegral_neg {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : ℝ, f (-x)) = ∫⁻ x : ℝ, f x := by
  calc
    (∫⁻ x : ℝ, f (-x)) = ∫⁻ x : ℝ, f x ∂((volume : Measure ℝ).map Neg.neg) :=
      (lintegral_map hf measurable_neg).symm
    _ = ∫⁻ x : ℝ, f x := by rw [volume_map_neg]

/-- Pushforward of `tentDiffMeasure` under `abs : ℝ → ℝ` equals `triangularSpacingMeasure`. -/
theorem map_abs_tentDiffMeasure_eq_triangularSpacingMeasure :
    tentDiffMeasure.map abs = triangularSpacingMeasure := by
  have habs_meas : Measurable (abs : ℝ → ℝ) := by fun_prop
  ext A hA
  rw [Measure.map_apply habs_meas hA, tentDiffMeasure, withDensity_apply _ (habs_meas hA),
    triangularSpacingMeasure, withDensity_apply _ hA, ← lintegral_indicator (habs_meas hA),
    ← lintegral_indicator hA]
  have hleft_supp : (∫⁻ z : ℝ, (abs ⁻¹' A).indicator (fun t ↦ ENNReal.ofReal (tentDiffPdf t)) z) =
      ∫⁻ z in Set.Ioo (-1 : ℝ) 1,
        (abs ⁻¹' A).indicator (fun t ↦ ENNReal.ofReal (tentDiffPdf t)) z := by
    rw [MeasureTheory.setLIntegral_congr Ioo_ae_eq_Icc, ← lintegral_indicator measurableSet_Icc]
    congr 1 with z
    by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
    · simp only [Set.indicator, hz, ↓reduceIte]
    · have h0 : tentDiffPdf z = 0 := by
        rw [tentDiffPdf_eq_indicator, Set.indicator_of_notMem hz]
      simp only [Set.indicator, hz, ↓reduceIte]; rw [h0]; simp
  have hsplit_union : (Set.Ioo (-1 : ℝ) 1) = Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 ∪ {0} := by
    ext z; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro hz; rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hz.1, hlt⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨hgt, hz.2⟩)
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl) <;> constructor <;> linarith
  have hdisj₁ : Disjoint (Set.Ioo (-1 : ℝ) 0) (Set.Ioo (0 : ℝ) 1) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_gt hz1.2 hz2.1
  have hdisj₂ : Disjoint (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1) ({0} : Set ℝ) := by
    rw [Set.disjoint_singleton_right]; simp
  rw [hleft_supp, hsplit_union, lintegral_union (measurableSet_singleton 0) hdisj₂,
    lintegral_union measurableSet_Ioo hdisj₁, lintegral_singleton,
    Real.volume_singleton, mul_zero, add_zero]
  have hpos_part : (∫⁻ z in Set.Ioo (0 : ℝ) 1,
      (abs ⁻¹' A).indicator (fun t ↦ ENNReal.ofReal (tentDiffPdf t)) z) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, A.indicator (fun t ↦ ENNReal.ofReal (1 - t)) r := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    by_cases hrA : r ∈ A <;>
      simp [Set.indicator, hrA, abs_of_pos hr.1, tentDiffPdf, sub_nonneg.mpr (le_of_lt hr.2)]
  have hneg_part : (∫⁻ z in Set.Ioo (-1 : ℝ) 0,
      (abs ⁻¹' A).indicator (fun t ↦ ENNReal.ofReal (tentDiffPdf t)) z) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, A.indicator (fun t ↦ ENNReal.ofReal (1 - t)) r := by
    have hm_ind : Measurable
        ((Set.Ioo (-1 : ℝ) 0).indicator
          ((abs ⁻¹' A).indicator fun t ↦ ENNReal.ofReal (tentDiffPdf t))) :=
      ((ENNReal.measurable_ofReal.comp measurable_tentDiffPdf).indicator
        (habs_meas hA)).indicator measurableSet_Ioo
    rw [← lintegral_indicator measurableSet_Ioo, ← volume_lintegral_neg hm_ind,
      ← lintegral_indicator measurableSet_Ioo]
    congr 1 with r
    by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
    · have hneg_mem : -r ∈ Set.Ioo (-1 : ℝ) 0 := by
        simp only [Set.mem_Ioo] at hr ⊢; exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
      by_cases hrA : r ∈ A <;> simp [Set.indicator, hneg_mem, hr, hrA, abs_neg,
        abs_of_pos hr.1, tentDiffPdf, sub_nonneg.mpr (le_of_lt hr.2)]
    · have hneg_not : -r ∉ Set.Ioo (-1 : ℝ) 0 := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hr ⊢
        rcases hr with hle | hge
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      simp [Set.indicator, hneg_not, hr]
  have hm_rhs : Measurable fun r : ℝ ↦ A.indicator (fun t ↦ ENNReal.ofReal (1 - t)) r :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator hA
  rw [hpos_part, hneg_part, ← two_mul, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_const_mul 2 (hm_rhs.indicator measurableSet_Ioo)]
  refine lintegral_congr_ae ?_
  have hne0 : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ 0 := by rw [ae_iff]; simp
  have hne1 : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [hne0, hne1] with r hr0 hr1
  by_cases hrIoo : r ∈ Set.Ioo (0 : ℝ) 1
  · by_cases hrA : r ∈ A
    · simp [Set.indicator, hrIoo, hrA, triangularSpacingPdf, le_of_lt hrIoo.1, le_of_lt hrIoo.2,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    · simp [Set.indicator, hrIoo, hrA]
  · have hnot_icc : r ∉ Set.Icc (0 : ℝ) 1 := by
      intro hrIcc
      apply hrIoo
      refine ⟨lt_of_le_of_ne hrIcc.1 (Ne.symm hr0), lt_of_le_of_ne hrIcc.2 hr1⟩
    have h0 : triangularSpacingPdf r = 0 := by
      rw [triangularSpacingPdf_eq_indicator, Set.indicator_of_notMem hnot_icc]
    simp only [Set.indicator, hrIoo, ↓reduceIte, mul_zero]; rw [h0]; simp

/-- Pushforward of `(TauCeti.Probability.uniformMeasure 0 1).prod
(TauCeti.Probability.uniformMeasure 0 1)` under `(x, y) ↦ |y - x|` equals
`triangularSpacingMeasure`. -/
theorem map_abs_sub_uniformProd_eq_triangularSpacingMeasure :
    ((TauCeti.Probability.uniformMeasure 0 1).prod
      (TauCeti.Probability.uniformMeasure 0 1)).map (fun p : ℝ × ℝ ↦ |p.2 - p.1|) =
      triangularSpacingMeasure := by
  have habs_meas : Measurable (abs : ℝ → ℝ) := by fun_prop
  rw [show (fun p : ℝ × ℝ ↦ |p.2 - p.1|) = abs ∘ (fun p : ℝ × ℝ ↦ p.2 - p.1) from rfl,
    ← Measure.map_map habs_meas (by fun_prop),
    map_sub_uniformProd_eq_tentDiffMeasure, map_abs_tentDiffMeasure_eq_triangularSpacingMeasure]

/-- If `X` and `Y` are independent `U(0, 1)` random variables on `(Ω, P)`, then `|Y - X|` has law
`triangularSpacingMeasure`. -/
theorem hasLaw_abs_sub_uniform_triangularSpacing {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P)
    (hY : pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P)
    (hXY : X ⟂ᵢ[P] Y) :
    HasLaw (fun ω ↦ |Y ω - X ω|) triangularSpacingMeasure P := by
  have habs_meas : Measurable (abs : ℝ → ℝ) := by fun_prop
  have hsub := hasLaw_sub_uniform_tentDiff hX hY hXY
  refine ⟨habs_meas.comp_aemeasurable hsub.aemeasurable, ?_⟩
  rw [show (fun ω ↦ |Y ω - X ω|) = abs ∘ (fun ω ↦ Y ω - X ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable habs_meas.aemeasurable hsub.aemeasurable,
    hsub.map_eq, map_abs_tentDiffMeasure_eq_triangularSpacingMeasure]

/-- Expectation of `|Y - X|` for independent `U(0, 1)` random variables equals `1 / 3`. -/
theorem expectation_abs_sub_uniform {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P)
    (hY : pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P)
    (hXY : X ⟂ᵢ[P] Y) :
    P[fun ω ↦ |Y ω - X ω|] = 1 / 3 := by
  rw [(hasLaw_abs_sub_uniform_triangularSpacing hX hY hXY).integral_eq,
    integral_id_triangularSpacingMeasure]

/-- Variance of `|Y - X|` for independent `U(0, 1)` random variables equals `1 / 18`. -/
theorem variance_abs_sub_uniform {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P)
    (hY : pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P)
    (hXY : X ⟂ᵢ[P] Y) :
    Var[fun ω ↦ |Y ω - X ω|; P] = 1 / 18 := by
  rw [(hasLaw_abs_sub_uniform_triangularSpacing hX hY hXY).variance_eq,
    variance_id_triangularSpacingMeasure]

/-! ### Support and Sharpness Witnesses -/

/-- `tentDiffMeasure` assigns full probability mass `1` to `[-1, 1]`. -/
theorem tentDiffMeasure_Icc_neg_one_one : tentDiffMeasure (Set.Icc (-1 : ℝ) 1) = 1 := by
  rw [tentDiffMeasure, withDensity_apply _ measurableSet_Icc,
    ← lintegral_indicator measurableSet_Icc]
  have hcongr : (fun z : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator
      (fun t ↦ ENNReal.ofReal (tentDiffPdf t)) z) =
      fun z : ℝ ↦ ENNReal.ofReal (tentDiffPdf z) := by
    ext z; by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
    · simp [Set.indicator, hz]
    · have h0 : tentDiffPdf z = 0 := by
        rw [tentDiffPdf_eq_indicator, Set.indicator_of_notMem hz]
      rw [h0]; simp [Set.indicator, hz]
  simp_rw [hcongr]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_tentDiffPdf
      (ae_of_all _ tentDiffPdf_nonneg),
    integral_tentDiffPdf, ENNReal.ofReal_one]

/-- `tentDiffMeasure` assigns zero mass to `(1, ∞)`. -/
theorem tentDiffMeasure_Ioi_one : tentDiffMeasure (Set.Ioi (1 : ℝ)) = 0 := by
  rw [tentDiffMeasure, withDensity_apply _ measurableSet_Ioi]
  refine setLIntegral_eq_zero measurableSet_Ioi fun z hz ↦ ?_
  have h0 : tentDiffPdf z = 0 := by
    rw [tentDiffPdf_eq_indicator,
      Set.indicator_of_notMem fun (h : z ∈ Set.Icc (-1 : ℝ) 1) ↦ not_lt_of_ge h.2 hz]
  rw [h0]; simp

/-- `triangularSpacingMeasure` assigns full probability mass `1` to `[0, 1]`. -/
theorem triangularSpacingMeasure_Icc_zero_one :
    triangularSpacingMeasure (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [triangularSpacingMeasure, withDensity_apply _ measurableSet_Icc,
    ← lintegral_indicator measurableSet_Icc]
  have hcongr : (fun r : ℝ ↦ (Set.Icc (0 : ℝ) 1).indicator
      (fun t ↦ ENNReal.ofReal (triangularSpacingPdf t)) r) =
      fun r : ℝ ↦ ENNReal.ofReal (triangularSpacingPdf r) := by
    ext r; by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
    · simp [Set.indicator, hr]
    · have h0 : triangularSpacingPdf r = 0 := by
        rw [triangularSpacingPdf_eq_indicator, Set.indicator_of_notMem hr]
      rw [h0]; simp [Set.indicator, hr]
  simp_rw [hcongr]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_triangularSpacingPdf
      (ae_of_all _ triangularSpacingPdf_nonneg),
    integral_triangularSpacingPdf, ENNReal.ofReal_one]

/-- `triangularSpacingMeasure` assigns zero mass to `(1, ∞)`. -/
theorem triangularSpacingMeasure_Ioi_one :
    triangularSpacingMeasure (Set.Ioi (1 : ℝ)) = 0 := by
  rw [triangularSpacingMeasure, withDensity_apply _ measurableSet_Ioi]
  refine setLIntegral_eq_zero measurableSet_Ioi fun r hr ↦ ?_
  have hnot : ¬ (0 ≤ r ∧ r ≤ 1) := fun h ↦ not_lt_of_ge h.2 hr
  simp [triangularSpacingPdf, hnot]

end ProbabilityTheory
