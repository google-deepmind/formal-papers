/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Discrete Total Variation Shift Distance and Smoothness Bounds

This module defines the unit-shift total variation distance `ProbabilityTheory.unitShiftTvDist` of
a measure on `ℕ` (normalized as `MeasureTheory.tvDist μ (μ.map (· + 1))`), establishes its
series representation, translation invariance, contraction under additive convolution, and
bounded-difference and interval-range expectation control, proves the two-point Bernoulli mixture
decomposition of Barbour and Xia (1999) and Brown and Phillips (1999), and derives the sharp
Brown–Phillips total-variation smoothness inequality for finite sums of independent `ℕ`-valued
random variables.

## Main declarations

- `ProbabilityTheory.unitShiftTvDist`, `ProbabilityTheory.unitShiftTvDist_def`,
  `ProbabilityTheory.unitShiftTvDist_nonneg`, `ProbabilityTheory.unitShiftTvDist_le_two`,
  `ProbabilityTheory.unitShiftTvDist_eq_tsum`,
  `ProbabilityTheory.unitShiftTvDist_eq_measureReal_zero_add_tsum`,
  `ProbabilityTheory.unitShiftTvDist_map_add_const`,
  `ProbabilityTheory.unitShiftTvDist_conv_le_left`,
  `ProbabilityTheory.unitShiftTvDist_conv_le_right`,
  `ProbabilityTheory.abs_integral_sub_succ_le_unitShiftTvDist`,
  `ProbabilityTheory.abs_integral_sub_succ_le_half_unitShiftTvDist`.
- `ProbabilityTheory.fairBernoulliMeasure`, `ProbabilityTheory.fairBernoulliMeasure_def`,
  `ProbabilityTheory.fairBernoulliMeasure_singleton_zero`,
  `ProbabilityTheory.fairBernoulliMeasure_singleton_one`,
  `ProbabilityTheory.fairBernoulliMeasure_singleton_of_two_le`,
  `ProbabilityTheory.isProbabilityMeasure_fairBernoulliMeasure`,
  `ProbabilityTheory.unitShiftTvDist_fairBernoulliMeasure`,
  `ProbabilityTheory.exists_twoPointMixture_of_unitShiftTvDist`.
- `ProbabilityTheory.unitShiftTvDist_convolutionPower_fairBernoulliMeasure`,
  `ProbabilityTheory.choose_half_mul_two_pow_eq_integral_cos`,
  `ProbabilityTheory.unitShiftTvDist_map_sum_le`.

## References

* Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*, arXiv:2105.07191
  (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal MeasureTheory

namespace ProbabilityTheory

/-! ### Unit-shift total variation distance on `ℕ` -/

/-- The unit-shift total variation distance of a measure `μ` on `ℕ`, defined using Mathlib's
total variation distance `MeasureTheory.tvDist` as `tvDist μ (μ.map (· + 1))`. -/
noncomputable def unitShiftTvDist (μ : Measure ℕ) : ℝ :=
  MeasureTheory.tvDist μ (μ.map (· + 1))

/-- Definitional unfolding of `unitShiftTvDist`. -/
theorem unitShiftTvDist_def (μ : Measure ℕ) :
    unitShiftTvDist μ = MeasureTheory.tvDist μ (μ.map (· + 1)) := by rfl

/-- `unitShiftTvDist` is always nonnegative. -/
theorem unitShiftTvDist_nonneg (μ : Measure ℕ) : 0 ≤ unitShiftTvDist μ :=
  tvDist_nonneg

/-- For a probability measure on `ℕ`, `unitShiftTvDist` is at most `2`. -/
theorem unitShiftTvDist_le_two (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    unitShiftTvDist μ ≤ 2 := by
  calc
    unitShiftTvDist μ ≤ μ.real Set.univ + (μ.map (· + 1)).real Set.univ := tvDist_le_add
    _ = 2 := by simp [probReal_univ]; norm_num

private lemma map_add_one_apply_zero (μ : Measure ℕ) : (μ.map (· + 1)) {0} = 0 := by
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton 0)]
  have hpre : ((· + 1 : ℕ → ℕ) ⁻¹' {0}) = ∅ := by ext k; simp
  simp [hpre]

private lemma map_add_one_apply_succ (μ : Measure ℕ) (k : ℕ) :
    (μ.map (· + 1)) {k + 1} = μ {k} := by
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton (k + 1))]
  have hpre : ((· + 1 : ℕ → ℕ) ⁻¹' {k + 1}) = {k} := by ext m; simp
  simp [hpre]

private lemma map_add_one_real_zero (μ : Measure ℕ) : (μ.map (· + 1)).real {0} = 0 := by
  simp [Measure.real, map_add_one_apply_zero]

private lemma map_add_one_real_succ (μ : Measure ℕ) (k : ℕ) :
    (μ.map (· + 1)).real {k + 1} = μ.real {k} := by
  simp [Measure.real, map_add_one_apply_succ]

/-- Series representation of `unitShiftTvDist` for a finite measure on `ℕ`. -/
theorem unitShiftTvDist_eq_tsum (μ : Measure ℕ) [IsFiniteMeasure μ] :
    unitShiftTvDist μ = ∑' k : ℕ, |μ.real {k} - (μ.map (· + 1)).real {k}| := by
  have hmap : IsFiniteMeasure (μ.map (· + 1)) :=
    Measure.isFiniteMeasure_map μ (· + 1)
  exact tvDist_eq_tsum_abs_singleton

/-- Expanded series representation of `unitShiftTvDist` separating the atom at `0`. -/
theorem unitShiftTvDist_eq_measureReal_zero_add_tsum (μ : Measure ℕ) [IsFiniteMeasure μ] :
    unitShiftTvDist μ = μ.real {0} + ∑' k : ℕ, |μ.real {k + 1} - μ.real {k}| := by
  have hmap : IsFiniteMeasure (μ.map (· + 1)) :=
    Measure.isFiniteMeasure_map μ (· + 1)
  rw [unitShiftTvDist_eq_tsum,
    (summable_abs_measureReal_singleton_sub (μ := μ) (ν := μ.map (· + 1))).tsum_eq_zero_add]
  simp [map_add_one_real_zero, map_add_one_real_succ, abs_of_nonneg measureReal_nonneg]

private lemma map_add_const_apply_of_lt (μ : Measure ℕ) {c m : ℕ} (hm : m < c) :
    (μ.map (· + c)) {m} = 0 := by
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton m)]
  have hpre : ((· + c : ℕ → ℕ) ⁻¹' {m}) = ∅ := by
    ext k
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    omega
  simp [hpre]

private lemma map_add_const_apply_add (μ : Measure ℕ) (c k : ℕ) :
    (μ.map (· + c)) {k + c} = μ {k} := by
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton (k + c))]
  have hpre : ((· + c : ℕ → ℕ) ⁻¹' {k + c}) = {k} := by ext m; simp
  simp [hpre]

/-- Translation invariance of `unitShiftTvDist` under shifting by a constant `c : ℕ`. -/
theorem unitShiftTvDist_map_add_const (μ : Measure ℕ) (c : ℕ) :
    unitShiftTvDist (μ.map (· + c)) = unitShiftTvDist μ := by
  by_cases hμ : IsFiniteMeasure μ
  · have hμc : IsFiniteMeasure (μ.map (· + c)) := Measure.isFiniteMeasure_map μ (· + c)
    have hcomm : (μ.map (· + c)).map (· + 1) = (μ.map (· + 1)).map (· + c) := by
      rw [Measure.map_map measurable_from_top measurable_from_top,
        Measure.map_map measurable_from_top measurable_from_top]
      congr 1; ext k; dsimp; omega
    rw [unitShiftTvDist_eq_tsum, unitShiftTvDist_eq_tsum, hcomm,
      ← Function.Injective.tsum_eq (add_left_injective c) fun m hm ↦ ?_]
    · simp only [Measure.real, map_add_const_apply_add]
    · by_contra hnot
      have hlt : m < c := by
        by_contra hge
        exact hnot ⟨m - c, Nat.sub_add_cancel (Nat.not_lt.1 hge)⟩
      simp [Function.mem_support, Measure.real, map_add_const_apply_of_lt _ hlt] at hm
  · have hnot : ¬ IsFiniteMeasure (μ.map (· + c)) := by
      intro h
      apply hμ
      refine ⟨?_⟩
      simpa [Measure.map_apply measurable_from_top MeasurableSet.univ] using h.measure_univ_lt_top
    rw [unitShiftTvDist_def, unitShiftTvDist_def,
      tvDist_of_not_isFiniteMeasure_left hnot, tvDist_of_not_isFiniteMeasure_left hμ]

private lemma map_add_one_conv (μ ν : Measure ℕ) [SFinite ν] :
    (μ ∗ ν).map (· + 1) = (μ.map (· + 1)) ∗ ν := by
  refine Measure.ext_of_singleton fun m ↦ ?_
  cases m with
  | zero =>
    rw [map_add_one_apply_zero, Measure.conv_apply_singleton_nat, Finset.sum_range_one]
    simp [map_add_one_apply_zero]
  | succ k =>
    rw [map_add_one_apply_succ, Measure.conv_apply_singleton_nat, Measure.conv_apply_singleton_nat]
    symm
    rw [Finset.sum_range_succ']
    simp [map_add_one_apply_zero, map_add_one_apply_succ]

/-- Convolution with a probability measure on the right does not increase `unitShiftTvDist`. -/
theorem unitShiftTvDist_conv_le_left (μ ν : Measure ℕ) [IsProbabilityMeasure ν] :
    unitShiftTvDist (μ ∗ ν) ≤ unitShiftTvDist μ := by
  by_cases hμ : IsFiniteMeasure μ
  · have hμν : IsFiniteMeasure (μ ∗ ν) := inferInstance
    have hmap : IsFiniteMeasure (μ.map (· + 1)) := Measure.isFiniteMeasure_map μ (· + 1)
    have hμ_map : IsFiniteMeasure ((μ.map (· + 1)) ∗ ν) := inferInstance
    rw [unitShiftTvDist_eq_tsum, unitShiftTvDist_eq_tsum, map_add_one_conv]
    let a : ℕ → ℝ := fun j ↦ |μ.real {j} - (μ.map (· + 1)).real {j}|
    let b : ℕ → ℝ := fun k ↦ ν.real {k}
    have ha_nonneg : ∀ j, 0 ≤ a j := fun _ ↦ abs_nonneg _
    have hb_nonneg : ∀ k, 0 ≤ b k := fun _ ↦ measureReal_nonneg
    have hpt (m : ℕ) :
        |(μ ∗ ν).real {m} - ((μ.map (· + 1)) ∗ ν).real {m}| ≤
          ∑ j ∈ Finset.range (m + 1), a j * b (m - j) := by
      have h1 : (μ ∗ ν).real {m} = ∑ j ∈ Finset.range (m + 1), μ.real {j} * ν.real {m - j} := by
        simp only [Measure.real, Measure.conv_apply_singleton_nat]
        rw [ENNReal.toReal_sum (fun j _ ↦
          ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top ν _))]
        refine Finset.sum_congr rfl fun j _ ↦ ENNReal.toReal_mul
      have h2 : ((μ.map (· + 1)) ∗ ν).real {m} =
          ∑ j ∈ Finset.range (m + 1), (μ.map (· + 1)).real {j} * ν.real {m - j} := by
        simp only [Measure.real, Measure.conv_apply_singleton_nat]
        rw [ENNReal.toReal_sum (fun j _ ↦
          ENNReal.mul_ne_top (measure_ne_top (μ.map (· + 1)) _) (measure_ne_top ν _))]
        refine Finset.sum_congr rfl fun j _ ↦ ENNReal.toReal_mul
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [← sub_mul, abs_mul, abs_of_nonneg (hb_nonneg (m - j))]
    have hsum_eq :
        (∑' m : ℕ, ENNReal.ofReal (∑ j ∈ Finset.range (m + 1), a j * b (m - j))) =
          ENNReal.ofReal (∑' j : ℕ, a j) := by
      have hprod :
          (∑' p : ℕ × ℕ, ENNReal.ofReal (a p.1) * ENNReal.ofReal (b p.2)) =
            (∑' j : ℕ, ENNReal.ofReal (a j)) * (∑' k : ℕ, ENNReal.ofReal (b k)) := by
        rw [tsum_prod']
        simp_rw [ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right]
      have hfib :
          (∑' p : ℕ × ℕ, ENNReal.ofReal (a p.1) * ENNReal.ofReal (b p.2)) =
            ∑' m : ℕ, ∑ j ∈ Finset.range (m + 1),
              ENNReal.ofReal (a j) * ENNReal.ofReal (b (m - j)) := by
        rw [← Equiv.tsum_eq (Equiv.sigmaFiberEquiv fun p : ℕ × ℕ ↦ p.1 + p.2), tsum_sigma']
        congr 1; ext m
        let e : Finset.range (m + 1) ≃ { p : ℕ × ℕ // p.1 + p.2 = m } :=
          { toFun := fun j ↦ ⟨(j.val, m - j.val), by have := Finset.mem_range.1 j.property; omega⟩
            invFun := fun p ↦ ⟨p.val.1, Finset.mem_range.2 (by omega)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun p ↦
              Subtype.ext (Prod.ext rfl (by have := p.property; dsimp at this ⊢; omega)) }
        rw [← Finset.tsum_subtype', ← Equiv.tsum_eq e]
        rfl
      have hμ_enn : (∑' j : ℕ, ENNReal.ofReal (a j)) = ENNReal.ofReal (∑' j : ℕ, a j) :=
        (ENNReal.ofReal_tsum_of_nonneg ha_nonneg
          (summable_abs_measureReal_singleton_sub (μ := μ) (ν := μ.map (· + 1)))).symm
      have hν_enn : (∑' k : ℕ, ENNReal.ofReal (b k)) = 1 := by
        have hsum1 : ∑' k : ℕ, ν {k} = 1 := by
          have h0 := (lintegral_countable' (μ := ν) (fun _ : ℕ ↦ (1 : ℝ≥0∞))).symm
          simpa using h0
        calc
          (∑' k : ℕ, ENNReal.ofReal (b k)) = ∑' k : ℕ, ν {k} := by
            congr 1; ext k
            simp [b, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]
          _ = 1 := hsum1
      calc
        (∑' m : ℕ, ENNReal.ofReal (∑ j ∈ Finset.range (m + 1), a j * b (m - j)))
            = ∑' m : ℕ, ∑ j ∈ Finset.range (m + 1),
                ENNReal.ofReal (a j) * ENNReal.ofReal (b (m - j)) := by
              congr 1; ext m
              rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (ha_nonneg j) (hb_nonneg _))]
              refine Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_mul (ha_nonneg j)
        _ = (∑' j : ℕ, ENNReal.ofReal (a j)) * (∑' k : ℕ, ENNReal.ofReal (b k)) :=
              hfib.symm.trans hprod
        _ = ENNReal.ofReal (∑' j : ℕ, a j) := by rw [hμ_enn, hν_enn, mul_one]
    have hle_enn :
        ENNReal.ofReal (∑' m : ℕ, |(μ ∗ ν).real {m} - ((μ.map (· + 1)) ∗ ν).real {m}|) ≤
          ENNReal.ofReal (∑' j : ℕ, a j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
        (summable_abs_measureReal_singleton_sub (μ := μ ∗ ν) (ν := (μ.map (· + 1)) ∗ ν)),
        ← hsum_eq]
      exact tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal (hpt m)
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg ha_nonneg)).1 hle_enn
  · have hnot : ¬ IsFiniteMeasure (μ ∗ ν) := by
      intro h
      apply hμ
      refine ⟨?_⟩
      have huniv : (μ ∗ ν) Set.univ = μ Set.univ := by
        calc
          (μ ∗ ν) Set.univ = ∫⁻ _ : ℕ, 1 ∂(μ ∗ ν) := by simp
          _ = ∫⁻ _ : ℕ, ∫⁻ _ : ℕ, 1 ∂ν ∂μ := Measure.lintegral_conv measurable_const
          _ = μ Set.univ := by simp
      simpa [huniv] using h.measure_univ_lt_top
    rw [unitShiftTvDist_def, unitShiftTvDist_def,
      tvDist_of_not_isFiniteMeasure_left hnot, tvDist_of_not_isFiniteMeasure_left hμ]

/-- Convolution with a probability measure on the left does not increase `unitShiftTvDist`. -/
theorem unitShiftTvDist_conv_le_right (μ ν : Measure ℕ) [IsProbabilityMeasure μ] :
    unitShiftTvDist (μ ∗ ν) ≤ unitShiftTvDist ν := by
  by_cases hν : IsFiniteMeasure ν
  · rw [Measure.conv_comm]
    exact unitShiftTvDist_conv_le_left ν μ
  · have hnot : ¬ IsFiniteMeasure (μ ∗ ν) := by
      intro h
      apply hν
      refine ⟨?_⟩
      have huniv : (μ ∗ ν) Set.univ = ν Set.univ := by
        calc
          (μ ∗ ν) Set.univ = ∫⁻ _ : ℕ, 1 ∂(μ ∗ ν) := by simp
          _ = ∫⁻ _ : ℕ, ∫⁻ _ : ℕ, 1 ∂ν ∂μ := Measure.lintegral_conv measurable_const
          _ = ν Set.univ := by simp
      simpa [huniv] using h.measure_univ_lt_top
    rw [unitShiftTvDist_def, unitShiftTvDist_def,
      tvDist_of_not_isFiniteMeasure_left hnot, tvDist_of_not_isFiniteMeasure_left hν]

private lemma summable_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] :
    Summable (fun k : ℕ ↦ μ.real {k}) := by
  have h1 : ∑' k : ℕ, μ {k} = μ Set.univ := by
    have h0 := (lintegral_countable' (μ := μ) (fun _ : ℕ ↦ (1 : ℝ≥0∞))).symm
    simpa using h0
  have h := ENNReal.summable_toReal (f := fun k : ℕ ↦ μ {k}) (by
    rw [h1]
    exact measure_ne_top μ Set.univ)
  simpa [Measure.real] using h

private lemma tsum_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] :
    ∑' k : ℕ, μ.real {k} = μ.real Set.univ := by
  have h1 : ∑' k : ℕ, μ {k} = μ Set.univ := by
    have h0 := (lintegral_countable' (μ := μ) (fun _ : ℕ ↦ (1 : ℝ≥0∞))).symm
    simpa using h0
  rw [Measure.real, ← h1, ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top μ {k})]
  rfl

/-- Expectation difference under a unit shift is bounded by `M * unitShiftTvDist μ` for any
observable bounded in absolute value by `M ≥ 0`. -/
theorem abs_integral_sub_succ_le_unitShiftTvDist (μ : Measure ℕ) [IsFiniteMeasure μ]
    {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ k, |f k| ≤ M) :
    |∫ k, f (k + 1) ∂μ - ∫ k, f k ∂μ| ≤ M * unitShiftTvDist μ := by
  have hmap : IsFiniteMeasure (μ.map (· + 1)) := Measure.isFiniteMeasure_map μ (· + 1)
  have hint_f : Integrable f μ :=
    Integrable.of_bound (Measurable.aestronglyMeasurable measurable_from_top) M
      (Filter.Eventually.of_forall fun k ↦ by simpa [Real.norm_eq_abs] using hf k)
  have hint_f_map : Integrable f (μ.map (· + 1)) :=
    Integrable.of_bound (Measurable.aestronglyMeasurable measurable_from_top) M
      (Filter.Eventually.of_forall fun k ↦ by simpa [Real.norm_eq_abs] using hf k)
  have hshift : (∫ k, f (k + 1) ∂μ) = ∫ k, f k ∂(μ.map (· + 1)) :=
    (integral_map measurable_from_top.aemeasurable
      (Measurable.aestronglyMeasurable measurable_from_top)).symm
  rw [hshift, integral_countable hint_f_map, integral_countable hint_f, unitShiftTvDist_eq_tsum]
  have hsum1 : Summable (fun k : ℕ ↦ (μ.map (· + 1)).real {k} * f k) :=
    ((summable_measureReal_singleton (μ.map (· + 1))).mul_left M).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm]
      exact mul_le_mul (hf k) le_rfl measureReal_nonneg hM
  have hsum2 : Summable (fun k : ℕ ↦ μ.real {k} * f k) :=
    ((summable_measureReal_singleton μ).mul_left M).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf k) measureReal_nonneg
  have hdom : Summable (fun k : ℕ ↦ M * |μ.real {k} - (μ.map (· + 1)).real {k}|) :=
    (summable_abs_measureReal_singleton_sub (μ := μ) (ν := μ.map (· + 1))).mul_left M
  have hnorm_sum :
      Summable (fun k : ℕ ↦ ‖((μ.map (· + 1)).real {k} - μ.real {k}) * f k‖) :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf k) (abs_nonneg _)
  have hdiff :
      (∑' k : ℕ, (μ.map (· + 1)).real {k} • f k) - (∑' k : ℕ, μ.real {k} • f k) =
        ∑' k : ℕ, ((μ.map (· + 1)).real {k} - μ.real {k}) * f k := by
    simp only [smul_eq_mul]
    rw [← hsum1.tsum_sub hsum2]
    congr 1; ext k; ring
  rw [hdiff, ← tsum_mul_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_mono hdom fun k ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf k) (abs_nonneg _)

/-- Expectation difference under a unit shift for an observable `f : ℕ → ℝ` taking values in
`[a, b]` (`a ≤ b`) is bounded by `((b - a) / 2) * unitShiftTvDist μ`. -/
theorem abs_integral_sub_succ_le_half_unitShiftTvDist (μ : Measure ℕ) [IsFiniteMeasure μ]
    {f : ℕ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ∀ k, a ≤ f k ∧ f k ≤ b) :
    |∫ k, f (k + 1) ∂μ - ∫ k, f k ∂μ| ≤ ((b - a) / 2) * unitShiftTvDist μ := by
  let c : ℝ := (a + b) / 2
  let M : ℝ := (b - a) / 2
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hg_bound : ∀ k, |f k - c| ≤ M := fun k ↦ by
    rw [abs_le]
    dsimp [c, M]
    constructor <;> linarith [(hf k).1, (hf k).2]
  let B : ℝ := max |a| |b|
  have hf_bound : ∀ k, |f k| ≤ B := fun k ↦ by
    dsimp [B]
    rw [abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_of_le_left (neg_le_abs a))) (by linarith [(hf k).1])
    · exact (hf k).2.trans ((le_abs_self b).trans (le_max_right _ _))
  have hint_f : Integrable f μ :=
    Integrable.of_bound (Measurable.aestronglyMeasurable measurable_from_top) B
      (Filter.Eventually.of_forall fun k ↦ by simpa [Real.norm_eq_abs] using hf_bound k)
  have hint_f1 : Integrable (fun k ↦ f (k + 1)) μ :=
    Integrable.of_bound (Measurable.aestronglyMeasurable measurable_from_top) B
      (Filter.Eventually.of_forall fun k ↦ by simpa [Real.norm_eq_abs] using hf_bound (k + 1))
  have hint_c : Integrable (fun _ : ℕ ↦ c) μ := integrable_const c
  have hsub_eq :
      (∫ k, (f (k + 1) - c) ∂μ) - (∫ k, (f k - c) ∂μ) =
        ∫ k, f (k + 1) ∂μ - ∫ k, f k ∂μ := by
    rw [integral_sub hint_f1 hint_c, integral_sub hint_f hint_c]
    ring
  simpa only [hsub_eq] using abs_integral_sub_succ_le_unitShiftTvDist μ hM hg_bound

/-! ### Fair Bernoulli law and two-point Bernoulli mixture decomposition -/

/-- The fair Bernoulli probability measure `(1/2) δ₀ + (1/2) δ₁` on `ℕ`. -/
noncomputable def fairBernoulliMeasure : Measure ℕ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1

/-- Definitional unfolding of `fairBernoulliMeasure`. -/
theorem fairBernoulliMeasure_def :
    fairBernoulliMeasure =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 := by rfl

/-- Mass of `{0}` under `fairBernoulliMeasure`. -/
@[simp, grind =]
theorem fairBernoulliMeasure_singleton_zero : fairBernoulliMeasure {0} = (2 : ℝ≥0∞)⁻¹ := by
  simp [fairBernoulliMeasure]

/-- Mass of `{1}` under `fairBernoulliMeasure`. -/
@[simp, grind =]
theorem fairBernoulliMeasure_singleton_one : fairBernoulliMeasure {1} = (2 : ℝ≥0∞)⁻¹ := by
  simp [fairBernoulliMeasure]

/-- Mass of `{k}` under `fairBernoulliMeasure` for `k ≥ 2`. -/
@[simp, grind =]
theorem fairBernoulliMeasure_singleton_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    fairBernoulliMeasure {k} = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [fairBernoulliMeasure, hk0, hk1]

/-- `fairBernoulliMeasure` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_fairBernoulliMeasure : IsProbabilityMeasure fairBernoulliMeasure :=
  ⟨by simp [fairBernoulliMeasure, ENNReal.inv_two_add_inv_two]⟩

/-- The unit-shift total variation distance of `fairBernoulliMeasure` equals `1`. -/
theorem unitShiftTvDist_fairBernoulliMeasure : unitShiftTvDist fairBernoulliMeasure = 1 := by
  rw [unitShiftTvDist_eq_measureReal_zero_add_tsum]
  have hs := summable_abs_measureReal_singleton_sub
    (μ := fairBernoulliMeasure) (ν := fairBernoulliMeasure.map (· + 1))
  have hs1 : Summable (fun k : ℕ ↦
      |fairBernoulliMeasure.real {k + 1} - fairBernoulliMeasure.real {k}|) := by
    have h := (summable_nat_add_iff 1).2 hs
    simpa [map_add_one_real_succ, abs_sub_comm] using h
  have h1 :
      (∑' k : ℕ, |fairBernoulliMeasure.real {k + 1} - fairBernoulliMeasure.real {k}|) =
        |fairBernoulliMeasure.real {1} - fairBernoulliMeasure.real {0}| +
          (|fairBernoulliMeasure.real {2} - fairBernoulliMeasure.real {1}| +
            ∑' k : ℕ, |fairBernoulliMeasure.real {k + 3} - fairBernoulliMeasure.real {k + 2}|) := by
    rw [hs1.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hs1).tsum_eq_zero_add]
  have htail :
      (∑' k : ℕ, |fairBernoulliMeasure.real {k + 3} - fairBernoulliMeasure.real {k + 2}|) = 0 := by
    convert tsum_zero with k
    simp [Measure.real, fairBernoulliMeasure_singleton_of_two_le (by omega : 2 ≤ k + 3),
      fairBernoulliMeasure_singleton_of_two_le (by omega : 2 ≤ k + 2)]
  rw [h1, htail]
  simp only [Measure.real, fairBernoulliMeasure_singleton_zero, fairBernoulliMeasure_singleton_one,
    fairBernoulliMeasure_singleton_of_two_le (by omega : 2 ≤ 2), ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.toReal_zero]
  norm_num

private lemma two_mul_min_eq_add_sub_abs (x y : ℝ) : 2 * min x y = x + y - |x - y| := by
  rcases le_total x y with h | h
  · simp [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · simp [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

private lemma tsum_min_succ_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ∑' k : ℕ, min (μ.real {k + 1}) (μ.real {k}) = 1 - unitShiftTvDist μ / 2 := by
  let p : ℕ → ℝ := fun k ↦ μ.real {k}
  have hp_sum : Summable p := summable_measureReal_singleton μ
  have hp_tsum : ∑' k : ℕ, p k = 1 := by
    rw [tsum_measureReal_singleton, probReal_univ]
  have hp_succ_sum : Summable (fun k : ℕ ↦ p (k + 1)) := (summable_nat_add_iff 1).2 hp_sum
  have hp_succ_tsum : ∑' k : ℕ, p (k + 1) = 1 - p 0 := by
    have h0 := hp_sum.tsum_eq_zero_add
    linarith
  have habs_sum : Summable (fun k : ℕ ↦ |p (k + 1) - p k|) := by
    have h := summable_abs_measureReal_singleton_sub (μ := μ) (ν := μ.map (· + 1))
    have h1 := (summable_nat_add_iff 1).2 h
    simpa [p, map_add_one_real_succ, abs_sub_comm] using h1
  have habs_tsum : ∑' k : ℕ, |p (k + 1) - p k| = unitShiftTvDist μ - p 0 := by
    rw [unitShiftTvDist_eq_measureReal_zero_add_tsum]
    ring
  have h2 :
      ∑' k : ℕ, 2 * min (p (k + 1)) (p k) = 2 - unitShiftTvDist μ := by
    have hfun : (fun k : ℕ ↦ 2 * min (p (k + 1)) (p k)) =
        fun k : ℕ ↦ (p (k + 1) + p k) - |p (k + 1) - p k| :=
      funext fun k ↦ two_mul_min_eq_add_sub_abs (p (k + 1)) (p k)
    rw [hfun, (hp_succ_sum.add hp_sum).tsum_sub habs_sum, hp_succ_sum.tsum_add hp_sum,
      hp_succ_tsum, hp_tsum, habs_tsum]
    ring
  rw [tsum_mul_left] at h2
  linarith

private lemma isProbabilityMeasure_sum_dirac_ofReal {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hsum : Summable w) (htsum : ∑' k : ℕ, w k = 1) :
    IsProbabilityMeasure (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac k) := by
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw hsum, htsum, ENNReal.ofReal_one]

private lemma sum_dirac_ofReal_apply_singleton (w : ℕ → ℝ) (m : ℕ) :
    (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac k) {m} =
      ENNReal.ofReal (w m) := by
  rw [Measure.sum_apply _ (measurableSet_singleton m),
    tsum_eq_single m (fun k hk ↦ by simp [hk])]
  simp

/-- Two-point Bernoulli mixture decomposition of Barbour and Xia (1999) and Brown and Phillips
(1999): any probability measure `μ` on `ℕ` splits as `(1 - δ) μ₀ + δ (ν ∗ fairBernoulliMeasure)`
where `δ = min (1 / 2) (1 - unitShiftTvDist μ / 2)`. -/
theorem exists_twoPointMixture_of_unitShiftTvDist (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    let δ := min (1 / 2 : ℝ) (1 - unitShiftTvDist μ / 2)
    ∃ μ₀ ν : Measure ℕ, IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure ν ∧
      μ = ENNReal.ofReal (1 - δ) • μ₀ + ENNReal.ofReal δ • (ν ∗ fairBernoulliMeasure) := by
  intro δ
  let p : ℕ → ℝ := fun k ↦ μ.real {k}
  let a : ℕ → ℝ := fun k ↦ min (p (k + 1)) (p k)
  let S : ℝ := ∑' k : ℕ, a k
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ le_min measureReal_nonneg measureReal_nonneg
  have ha_le_left : ∀ k, a k ≤ p (k + 1) := fun k ↦ min_le_left _ _
  have ha_le_right : ∀ k, a k ≤ p k := fun k ↦ min_le_right _ _
  have ha_sum : Summable a :=
    (summable_measureReal_singleton μ).of_nonneg_of_le ha_nonneg ha_le_right
  have hS_eq : S = 1 - unitShiftTvDist μ / 2 := tsum_min_succ_eq μ
  have hS_nonneg : 0 ≤ S := tsum_nonneg ha_nonneg
  have hδ_nonneg : 0 ≤ δ := le_min (by norm_num) (hS_eq ▸ hS_nonneg)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_S : δ ≤ S := hS_eq ▸ min_le_right _ _
  rcases eq_or_lt_of_le hδ_nonneg with hδ0 | hδ_pos
  · refine ⟨μ, Measure.dirac 0, inferInstance, inferInstance, ?_⟩
    simp [← hδ0]
  · have hS_pos : 0 < S := lt_of_lt_of_le hδ_pos hδ_le_S
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hδS_le_one : δ / S ≤ 1 := (div_le_one hS_pos).2 hδ_le_S
    let w : ℕ → ℝ := fun k ↦ a k / S
    have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ div_nonneg (ha_nonneg k) hS_pos.le
    have hw_sum : Summable w := ha_sum.div_const S
    have hw_tsum : ∑' k : ℕ, w k = 1 := by
      rw [tsum_div_const, div_self hS_pos.ne']
    let ν : Measure ℕ := Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac k
    have hν_prob : IsProbabilityMeasure ν :=
      isProbabilityMeasure_sum_dirac_ofReal hw_nonneg hw_sum hw_tsum
    have hconv_zero : (ν ∗ fairBernoulliMeasure).real {0} = w 0 / 2 := by
      simp only [Measure.real, Measure.conv_apply_singleton_nat]
      rw [Finset.sum_range_one]
      dsimp only [ν]
      rw [Nat.sub_zero, fairBernoulliMeasure_singleton_zero,
        sum_dirac_ofReal_apply_singleton w 0, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hw_nonneg 0), ENNReal.toReal_inv]
      simp [div_eq_mul_inv]
    have hconv_succ (k : ℕ) :
        (ν ∗ fairBernoulliMeasure).real {k + 1} = (w k + w (k + 1)) / 2 := by
      simp only [Measure.real, Measure.conv_apply_singleton_nat]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hzero :
          ∑ j ∈ Finset.range k, ν {j} * fairBernoulliMeasure {k + 1 - j} = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt : j < k := Finset.mem_range.1 hj
        simp [fairBernoulliMeasure_singleton_of_two_le (by omega : 2 ≤ k + 1 - j)]
      rw [hzero, zero_add]
      have hsub1 : k + 1 - k = 1 := by omega
      have hsub2 : k + 1 - (k + 1) = 0 := by omega
      dsimp only [ν]
      rw [hsub1, hsub2, fairBernoulliMeasure_singleton_one, fairBernoulliMeasure_singleton_zero,
        sum_dirac_ofReal_apply_singleton w k,
        sum_dirac_ofReal_apply_singleton w (k + 1),
        ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hw_nonneg k), ENNReal.toReal_ofReal (hw_nonneg (k + 1)),
        ENNReal.toReal_inv]
      norm_num
      ring
    let q : ℕ → ℝ := fun m ↦ (p m - δ * (ν ∗ fairBernoulliMeasure).real {m}) / (1 - δ)
    have hq_nonneg : ∀ m, 0 ≤ q m := by
      intro m
      refine div_nonneg (sub_nonneg.2 ?_) h1δ_pos.le
      cases m with
      | zero =>
        rw [hconv_zero]
        have h1 : δ * (w 0 / 2) = (δ / S) * a 0 / 2 := by simp [w]; ring
        rw [h1]
        have h2 : (δ / S) * a 0 ≤ 1 * p 0 :=
          mul_le_mul hδS_le_one (ha_le_right 0) (ha_nonneg 0) zero_le_one
        linarith [(measureReal_nonneg : 0 ≤ p 0)]
      | succ k =>
        rw [hconv_succ]
        have h1 : δ * ((w k + w (k + 1)) / 2) = (δ / S) * (a k + a (k + 1)) / 2 := by
          simp [w]; ring
        rw [h1]
        have h2 : (δ / S) * (a k + a (k + 1)) ≤ 1 * (p (k + 1) + p (k + 1)) :=
          mul_le_mul hδS_le_one (add_le_add (ha_le_left k) (ha_le_right (k + 1)))
            (add_nonneg (ha_nonneg k) (ha_nonneg (k + 1))) zero_le_one
        linarith
    have hconv_prob : IsProbabilityMeasure (ν ∗ fairBernoulliMeasure) := inferInstance
    have hq_sum : Summable q :=
      ((summable_measureReal_singleton μ).sub
        ((summable_measureReal_singleton (ν ∗ fairBernoulliMeasure)).mul_left δ)).div_const (1 - δ)
    have hq_tsum : ∑' m : ℕ, q m = 1 := by
      rw [tsum_div_const,
        (summable_measureReal_singleton μ).tsum_sub
          ((summable_measureReal_singleton (ν ∗ fairBernoulliMeasure)).mul_left δ),
        tsum_mul_left, tsum_measureReal_singleton, tsum_measureReal_singleton,
        probReal_univ, probReal_univ, mul_one, div_self h1δ_pos.ne']
    let μ₀ : Measure ℕ := Measure.sum fun m : ℕ ↦ ENNReal.ofReal (q m) • Measure.dirac m
    have hμ₀_prob : IsProbabilityMeasure μ₀ :=
      isProbabilityMeasure_sum_dirac_ofReal hq_nonneg hq_sum hq_tsum
    refine ⟨μ₀, ν, hμ₀_prob, hν_prob, Measure.ext_of_singleton fun m ↦ ?_⟩
    have hcomb :
        (1 - δ) * q m + δ * (ν ∗ fairBernoulliMeasure).real {m} = p m := by
      simp only [q]
      field_simp [h1δ_pos.ne']
      ring
    simp only [add_apply, smul_apply, smul_eq_mul]
    dsimp only [μ₀]
    rw [sum_dirac_ofReal_apply_singleton q m,
      ← ENNReal.ofReal_mul h1δ_pos.le,
      ← ENNReal.ofReal_toReal (measure_ne_top (ν ∗ fairBernoulliMeasure) {m}),
      ← ENNReal.ofReal_mul hδ_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg h1δ_pos.le (hq_nonneg m))
        (mul_nonneg hδ_pos.le ENNReal.toReal_nonneg)]
    have hreal_eq :
        (1 - δ) * q m + δ * ((ν ∗ fairBernoulliMeasure) {m}).toReal = (μ {m}).toReal := hcomb
    rw [hreal_eq, ENNReal.ofReal_toReal (measure_ne_top μ {m})]

/-! ### Central binomial powers and Brown–Phillips smoothness inequality -/

private lemma convolutionPower_fairBernoulliMeasure_real_singleton (n k : ℕ) :
    (fairBernoulliMeasure.convolutionPower n).real {k} =
      (Nat.choose n k : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  induction n generalizing k with
  | zero =>
    rw [Measure.convolutionPower_zero]
    cases k with
    | zero => simp [Measure.real]
    | succ m => simp [Measure.real]
  | succ n ih =>
    rw [Measure.convolutionPower_succ]
    cases k with
    | zero =>
      simp only [Measure.real, Measure.conv_apply_singleton_nat]
      rw [Finset.sum_range_one, Nat.sub_zero, fairBernoulliMeasure_singleton_zero,
        ENNReal.toReal_mul, ENNReal.toReal_inv]
      have h0 : ((fairBernoulliMeasure.convolutionPower n) {0}).toReal =
          (Nat.choose n 0 : ℝ) * (2 : ℝ)⁻¹ ^ n := ih 0
      rw [h0]
      simp [pow_succ]
    | succ m =>
      simp only [Measure.real, Measure.conv_apply_singleton_nat]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hzero :
          ∑ j ∈ Finset.range m,
            (fairBernoulliMeasure.convolutionPower n) {j} *
              fairBernoulliMeasure {m + 1 - j} = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt : j < m := Finset.mem_range.1 hj
        simp [fairBernoulliMeasure_singleton_of_two_le (by omega : 2 ≤ m + 1 - j)]
      rw [hzero, zero_add]
      have hsub1 : m + 1 - m = 1 := by omega
      have hsub2 : m + 1 - (m + 1) = 0 := by omega
      rw [hsub1, hsub2, fairBernoulliMeasure_singleton_one, fairBernoulliMeasure_singleton_zero,
        ENNReal.toReal_add
          (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp))
          (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
      have ihm : ((fairBernoulliMeasure.convolutionPower n) {m}).toReal =
          (Nat.choose n m : ℝ) * (2 : ℝ)⁻¹ ^ n := ih m
      have ihm1 : ((fairBernoulliMeasure.convolutionPower n) {m + 1}).toReal =
          (Nat.choose n (m + 1) : ℝ) * (2 : ℝ)⁻¹ ^ n := ih (m + 1)
      rw [ihm, ihm1, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      norm_num
      ring

private lemma choose_le_choose_succ_of_lt_half {n k : ℕ} (hk : k < n / 2) :
    Nat.choose n k ≤ Nat.choose n (k + 1) := by
  have hrec := Nat.choose_succ_right_eq n k
  have hle : k + 1 ≤ n - k := by omega
  have hmul : (k + 1) * Nat.choose n k ≤ (k + 1) * Nat.choose n (k + 1) := by
    rw [mul_comm (k + 1) (Nat.choose n k), mul_comm (k + 1) (Nat.choose n (k + 1)), hrec]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

private lemma choose_succ_le_choose_of_half_le {n k : ℕ} (hk : n / 2 ≤ k) :
    Nat.choose n (k + 1) ≤ Nat.choose n k := by
  have hrec := Nat.choose_succ_right_eq n k
  have hle : n - k ≤ k + 1 := by omega
  have hmul : (k + 1) * Nat.choose n (k + 1) ≤ (k + 1) * Nat.choose n k := by
    rw [mul_comm (k + 1) (Nat.choose n (k + 1)), mul_comm (k + 1) (Nat.choose n k), hrec]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

/-- Exact unit-shift total variation distance of the `n`-fold convolution power of
`fairBernoulliMeasure`. -/
theorem unitShiftTvDist_convolutionPower_fairBernoulliMeasure (n : ℕ) :
    unitShiftTvDist (fairBernoulliMeasure.convolutionPower n) =
      2 * ((Nat.choose n (n / 2) : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
  let b : ℕ → ℝ := fun k ↦ (Nat.choose n k : ℝ) * (2 : ℝ)⁻¹ ^ n
  rw [unitShiftTvDist_eq_measureReal_zero_add_tsum]
  simp_rw [convolutionPower_fairBernoulliMeasure_real_singleton]
  have hsum_fin :
      (∑' k : ℕ, |b (k + 1) - b k|) = ∑ k ∈ Finset.range (n + 1), |b (k + 1) - b k| := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hgt : n + 1 ≤ k := by simpa using hk
    have h0 : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h1 : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [b, h0, h1]
  change b 0 + (∑' k : ℕ, |b (k + 1) - b k|) = 2 * b (n / 2)
  rw [hsum_fin, ← Finset.sum_range_add_sum_Ico _ (by omega : n / 2 ≤ n + 1)]
  have hleft :
      ∑ k ∈ Finset.range (n / 2), |b (k + 1) - b k| = b (n / 2) - b 0 := by
    have heq :
        ∑ k ∈ Finset.range (n / 2), |b (k + 1) - b k| =
          ∑ k ∈ Finset.range (n / 2), (b (k + 1) - b k) := by
      refine Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (sub_nonneg.2 ?_)
      have hle : Nat.choose n k ≤ Nat.choose n (k + 1) :=
        choose_le_choose_succ_of_lt_half (Finset.mem_range.1 hk)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle) (by positivity)
    rw [heq, Finset.sum_range_sub]
  have hright :
      ∑ k ∈ Finset.Ico (n / 2) (n + 1), |b (k + 1) - b k| = b (n / 2) - b (n + 1) := by
    have heq :
        ∑ k ∈ Finset.Ico (n / 2) (n + 1), |b (k + 1) - b k| =
          ∑ k ∈ Finset.Ico (n / 2) (n + 1), (b k - b (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [abs_sub_comm]
      refine abs_of_nonneg (sub_nonneg.2 ?_)
      have hle : Nat.choose n (k + 1) ≤ Nat.choose n k :=
        choose_succ_le_choose_of_half_le (Finset.mem_Ico.1 hk).1
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle) (by positivity)
    rw [heq, Finset.sum_Ico_eq_sum_range]
    have hshift :
        (∑ k ∈ Finset.range (n + 1 - n / 2), (b (n / 2 + k) - b (n / 2 + k + 1))) =
          ∑ k ∈ Finset.range (n + 1 - n / 2), (b (n / 2 + k) - b (n / 2 + (k + 1))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2
    rw [hshift, Finset.sum_range_sub' (fun k ↦ b (n / 2 + k)) (n + 1 - n / 2), add_zero]
    congr 2; omega
  have hbn1 : b (n + 1) = 0 := by
    dsimp only [b]
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp
  rw [hleft, hright, hbn1]
  ring

private lemma integral_cos_pow_odd_eq_zero (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m + 1)) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (fun θ ↦ (Real.cos θ) ^ (2 * m + 1)) Real.pi
    (a := 0) (b := Real.pi)
  have hneg :
      (∫ θ in (0 : ℝ)..Real.pi, (Real.cos (Real.pi - θ)) ^ (2 * m + 1)) =
        -∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m + 1) := by
    have hfun :
        (fun θ : ℝ ↦ (Real.cos (Real.pi - θ)) ^ (2 * m + 1)) =
          fun θ : ℝ ↦ -((Real.cos θ) ^ (2 * m + 1)) := by
      funext θ
      rw [Real.cos_pi_sub, (by exact ⟨m, rfl⟩ : Odd (2 * m + 1)).neg_pow]
    rw [hfun, intervalIntegral.integral_neg]
  simp only [sub_self, sub_zero] at h
  linarith

private lemma intervalIntegral_zero_pi_even_symm {f : ℝ → ℝ} (hf : Continuous f)
    (hsymm : ∀ x, f (Real.pi - x) = f x) :
    (∫ θ in (0 : ℝ)..Real.pi, f θ) = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hf.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have hrefl : (∫ θ in (Real.pi / 2)..Real.pi, f θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
    have h := intervalIntegral.integral_comp_sub_left f Real.pi (a := 0) (b := Real.pi / 2)
    have hpi2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    simp_rw [hsymm, sub_zero, hpi2] at h
    exact h.symm
  rw [← hsplit, hrefl]; ring

private lemma integral_cos_pow_even_eq_integral_sin_pow (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m)) =
      ∫ x in (0 : ℝ)..Real.pi, (Real.sin x) ^ (2 * m) := by
  rw [intervalIntegral_zero_pi_even_symm (f := fun θ ↦ (Real.cos θ) ^ (2 * m))
      (by fun_prop) (fun x ↦ by rw [Real.cos_pi_sub, (even_two_mul m).neg_pow]),
    intervalIntegral_zero_pi_even_symm (f := fun x ↦ (Real.sin x) ^ (2 * m))
      (by fun_prop) (fun x ↦ by rw [Real.sin_pi_sub])]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left (fun x ↦ (Real.cos x) ^ (2 * m))
    (Real.pi / 2) (a := 0) (b := Real.pi / 2)
  simpa [sub_zero, sub_self, Real.cos_pi_div_two_sub] using h.symm

private lemma succ_mul_choose_two_mul_add_one (m : ℕ) :
    (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
  have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at h
    exact h.symm
  have hrec : Nat.choose (2 * m) (m + 1) * (m + 1) = Nat.choose (2 * m) m * m := by
    have h := Nat.choose_succ_right_eq (2 * m) m
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at h
    exact h
  calc
    (m + 1) * Nat.choose (2 * m + 1) m
        = (m + 1) * Nat.choose (2 * m + 1) (m + 1) := by rw [hsym]
    _ = Nat.choose (2 * m) m * (m + 1) + Nat.choose (2 * m) (m + 1) * (m + 1) := by
          rw [Nat.choose_succ_succ]; ring
    _ = Nat.choose (2 * m) m * (m + 1) + Nat.choose (2 * m) m * m := by rw [hrec]
    _ = (2 * m + 1) * Nat.choose (2 * m) m := by ring

private lemma choose_two_mul_step (m : ℕ) :
    (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * (m + 1)) =
      ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
        ((Nat.choose (2 * m) m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m)) := by
  have hnat :
      (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
        2 * (2 * m + 1) * Nat.choose (2 * m) m := by
    have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub] at h
      exact h
    rw [h2m2]
    calc
      (m + 1) * Nat.choose (2 * m + 2) (m + 1)
          = (m + 1) * (Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1)) := by
            rw [Nat.choose_succ_succ]
      _ = 2 * ((m + 1) * Nat.choose (2 * m + 1) m) := by rw [hsym]; ring
      _ = 2 * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [succ_mul_choose_two_mul_add_one]
      _ = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by ring
  have hcast :
      ((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast hnat
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2m2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
  have hpow : (2 : ℝ)⁻¹ ^ (2 * (m + 1)) = (2 : ℝ)⁻¹ ^ (2 * m) * (1 / 4) := by
    have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m, pow_add]
    norm_num
  rw [hpow]
  calc
    (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * ((2 : ℝ)⁻¹ ^ (2 * m) * (1 / 4))
        = (((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)) / ((m : ℝ) + 1) *
            ((2 : ℝ)⁻¹ ^ (2 * m) * (1 / 4)) := by field_simp [hm1]
    _ = (2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ)) / ((m : ℝ) + 1) *
          ((2 : ℝ)⁻¹ ^ (2 * m) * (1 / 4)) := by rw [hcast]
    _ = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
          ((Nat.choose (2 * m) m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m)) := by
        field_simp [hm1, h2m2]
        ring

private lemma choose_two_mul_eq_integral_sin_pow (m : ℕ) :
    (Nat.choose (2 * m) m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m) =
      Real.pi⁻¹ * ∫ x in (0 : ℝ)..Real.pi, (Real.sin x) ^ (2 * m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [choose_two_mul_step, ih]
    have hsin :
        (∫ x in (0 : ℝ)..Real.pi, (Real.sin x) ^ (2 * (m + 1))) =
          ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
            ∫ x in (0 : ℝ)..Real.pi, (Real.sin x) ^ (2 * m) := by
      have h := integral_sin_pow (a := 0) (b := Real.pi) (n := 2 * m)
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h2m2]
      simpa using h
    rw [hsin]
    ring

/-- Exact cosine integral identity for central binomial probabilities over `[0, π]`. -/
theorem choose_half_mul_two_pow_eq_integral_cos (n : ℕ) :
    (Nat.choose n (n / 2) : ℝ) * (2 : ℝ)⁻¹ ^ n =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, ((1 + Real.cos θ) / 2) * (Real.cos θ) ^ n := by
  have hint1 :
      IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * (Real.cos θ) ^ n) volume 0 Real.pi :=
    (continuous_const.mul (Real.continuous_cos.pow n)).intervalIntegrable _ _
  have hint2 :
      IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * (Real.cos θ) ^ (n + 1)) volume 0 Real.pi :=
    (continuous_const.mul (Real.continuous_cos.pow (n + 1))).intervalIntegrable _ _
  have hfun :
      (fun θ : ℝ ↦ ((1 + Real.cos θ) / 2) * (Real.cos θ) ^ n) =
        fun θ : ℝ ↦ (1 / 2 : ℝ) * (Real.cos θ) ^ n + (1 / 2 : ℝ) * (Real.cos θ) ^ (n + 1) := by
    funext θ; rw [pow_succ]; ring
  rw [hfun, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hhalf : (m + m) / 2 = m := by omega
    have h2m : m + m = 2 * m := by omega
    rw [hhalf, h2m, integral_cos_pow_even_eq_integral_sin_pow m,
      integral_cos_pow_odd_eq_zero m]
    have hsin :
        (∫ x in (0 : ℝ)..Real.pi, (Real.sin x) ^ (2 * m)) =
          Real.pi * ((Nat.choose (2 * m) m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m)) := by
      have h := choose_two_mul_eq_integral_sin_pow m
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi] at h ⊢
      linarith
    rw [hsin, mul_zero, add_zero]
    field_simp [Real.pi_ne_zero]
  · have hhalf : (2 * m + 1) / 2 = m := by omega
    have h2m2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [hhalf, h2m2, integral_cos_pow_odd_eq_zero m,
      integral_cos_pow_even_eq_integral_sin_pow (m + 1)]
    have hsin :
        (∫ x in (0 : ℝ)..Real.pi, (Real.sin x) ^ (2 * (m + 1))) =
          Real.pi * ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * (m + 1))) := by
      have h := choose_two_mul_eq_integral_sin_pow (m + 1)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi] at h ⊢
      linarith
    have hbinom :
        (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * (m + 1)) =
          (Nat.choose (2 * m + 1) m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m + 1) := by
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
        have hsub : 2 * m + 1 - m = m + 1 := by omega
        rw [hsub] at h
        exact h
      have hnat : Nat.choose (2 * (m + 1)) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
        have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [h2, Nat.choose_succ_succ, hsym]
        ring
      have hcast :
          (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) = 2 * (Nat.choose (2 * m + 1) m : ℝ) := by
        exact_mod_cast hnat
      have hpow : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hcast, hpow, pow_succ]
      ring
    rw [hsin, hbinom, mul_zero, zero_add]
    field_simp [Real.pi_ne_zero]

private lemma unitShiftTvDist_smul_of_ne_top {c : ℝ≥0∞} (hc : c ≠ ⊤) (μ : Measure ℕ) :
    unitShiftTvDist (c • μ) = c.toReal * unitShiftTvDist μ := by
  by_cases hc0 : c = 0
  · subst hc0
    simp [unitShiftTvDist_def]
  · by_cases hμ : IsFiniteMeasure μ
    · have hμc : IsFiniteMeasure (c • μ) := by
        refine ⟨?_⟩
        simp only [smul_apply, smul_eq_mul, ENNReal.mul_lt_top_iff]
        exact Or.inl ⟨hc.lt_top, measure_lt_top μ Set.univ⟩
      have hmap : IsFiniteMeasure (μ.map (· + 1)) := Measure.isFiniteMeasure_map μ (· + 1)
      have hmapc : IsFiniteMeasure ((c • μ).map (· + 1)) :=
        Measure.isFiniteMeasure_map (c • μ) (· + 1)
      have hsucc : Measurable (fun x : ℕ ↦ x + 1) := measurable_id'.add_const 1
      rw [unitShiftTvDist_eq_tsum, unitShiftTvDist_eq_tsum,
        Measure.map_smul c hsucc.aemeasurable, ← tsum_mul_left]
      congr 1; ext k
      simp only [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg]
    · have hnot : ¬ IsFiniteMeasure (c • μ) := by
        intro h
        apply hμ
        refine ⟨?_⟩
        have huniv := h.measure_univ_lt_top
        simp only [smul_apply, smul_eq_mul, ENNReal.mul_lt_top_iff] at huniv
        rcases huniv with ⟨_, h2⟩ | h1 | h2
        · exact h2
        · exact absurd h1 hc0
        · rw [h2]
          exact ENNReal.zero_lt_top
      rw [unitShiftTvDist_def, unitShiftTvDist_def,
        tvDist_of_not_isFiniteMeasure_left hnot, tvDist_of_not_isFiniteMeasure_left hμ, mul_zero]

private lemma unitShiftTvDist_add_le (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    unitShiftTvDist (μ + ν) ≤ unitShiftTvDist μ + unitShiftTvDist ν := by
  have hmap1 : IsFiniteMeasure (μ.map (· + 1)) := Measure.isFiniteMeasure_map μ (· + 1)
  have hmap2 : IsFiniteMeasure (ν.map (· + 1)) := Measure.isFiniteMeasure_map ν (· + 1)
  have hmap12 : IsFiniteMeasure ((μ + ν).map (· + 1)) :=
    Measure.isFiniteMeasure_map (μ + ν) (· + 1)
  have hsucc : Measurable (fun x : ℕ ↦ x + 1) := measurable_id'.add_const 1
  rw [unitShiftTvDist_eq_tsum, unitShiftTvDist_eq_tsum, unitShiftTvDist_eq_tsum,
    ← (summable_abs_measureReal_singleton_sub (μ := μ) (ν := μ.map (· + 1))).tsum_add
      (summable_abs_measureReal_singleton_sub (μ := ν) (ν := ν.map (· + 1)))]
  refine (summable_abs_measureReal_singleton_sub
      (μ := μ + ν) (ν := (μ + ν).map (· + 1))).tsum_mono
    ((summable_abs_measureReal_singleton_sub (μ := μ) (ν := μ.map (· + 1))).add
      (summable_abs_measureReal_singleton_sub (μ := ν) (ν := ν.map (· + 1)))) fun k ↦ ?_
  dsimp only
  rw [Measure.map_add μ ν hsucc]
  simp only [Measure.real, add_apply,
    ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top ν _),
    ENNReal.toReal_add (measure_ne_top (μ.map (· + 1)) _) (measure_ne_top (ν.map (· + 1)) _)]
  have hrew :
      ((μ {k}).toReal + (ν {k}).toReal) -
          (((μ.map (· + 1)) {k}).toReal + ((ν.map (· + 1)) {k}).toReal) =
        ((μ {k}).toReal - ((μ.map (· + 1)) {k}).toReal) +
          ((ν {k}).toReal - ((ν.map (· + 1)) {k}).toReal) := by ring
  rw [hrew]
  exact abs_add_le _ _

private lemma unitShiftTvDist_finset_sum_le {ι : Type*} (s : Finset ι)
    (w : ι → ℝ≥0∞) (hw : ∀ i ∈ s, w i ≠ ⊤) (σ : ι → Measure ℕ)
    (hσ : ∀ i ∈ s, IsFiniteMeasure (σ i)) :
    unitShiftTvDist (∑ i ∈ s, w i • σ i) ≤ ∑ i ∈ s, (w i).toReal * unitShiftTvDist (σ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [unitShiftTvDist_def, tvDist_self]
  | @insert a s ha ih =>
    have hw_a : w a ≠ ⊤ := hw a (Finset.mem_insert_self a s)
    have hσ_a : IsFiniteMeasure (σ a) := hσ a (Finset.mem_insert_self a s)
    have hfin_a : IsFiniteMeasure (w a • σ a) := by
      refine ⟨?_⟩
      simp only [smul_apply, smul_eq_mul, ENNReal.mul_lt_top_iff]
      exact Or.inl ⟨hw_a.lt_top, measure_lt_top (σ a) Set.univ⟩
    have hfin_s : IsFiniteMeasure (∑ i ∈ s, w i • σ i) := by
      refine ⟨?_⟩
      rw [sum_apply]
      simp only [smul_apply, smul_eq_mul, ENNReal.sum_lt_top]
      intro i hi
      have hwi : w i ≠ ⊤ := hw i (Finset.mem_insert_of_mem hi)
      have hσi : IsFiniteMeasure (σ i) := hσ i (Finset.mem_insert_of_mem hi)
      rw [ENNReal.mul_lt_top_iff]
      exact Or.inl ⟨hwi.lt_top, measure_lt_top (σ i) Set.univ⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (unitShiftTvDist_add_le _ _).trans ?_
    rw [unitShiftTvDist_smul_of_ne_top hw_a]
    exact add_le_add_right
      (ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi))) _

private lemma iIndepFun_piecewise_zero {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℕ}
    (h_indep : iIndepFun X P) (h_meas : ∀ j ∈ s, Measurable (X j)) :
    iIndepFun (fun j ω ↦ if j ∈ s then X j ω else 0) P ∧
      ∀ j, Measurable (fun ω ↦ if j ∈ s then X j ω else 0) := by
  let X' : ι → Ω → ℕ := fun j ω ↦ if j ∈ s then X j ω else 0
  have hX'_meas : ∀ j, Measurable (X' j) := by
    intro j
    by_cases hj : j ∈ s
    · simp [X', hj, h_meas j hj]
    · simp [X', hj]
  refine ⟨?_, hX'_meas⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let T : Finset ι := S.filter (· ∈ s)
  have hT_sub : T ⊆ s := fun j hj ↦ (Finset.mem_filter.1 hj).2
  by_cases h0 : ∀ j ∈ S \ T, (0 : ℕ) ∈ sets j
  · have hinter : (⋂ j ∈ S, X' j ⁻¹' sets j) = ⋂ j ∈ T, X j ⁻¹' sets j := by
      ext ω
      simp only [mem_iInter, mem_preimage]
      constructor
      · intro h j hj
        simpa [X', (Finset.mem_filter.1 hj).2] using h j (Finset.mem_filter.1 hj).1
      · intro h j hjS
        by_cases hjs : j ∈ s
        · simpa [X', hjs] using h j (Finset.mem_filter.2 ⟨hjS, hjs⟩)
        · have hjST : j ∈ S \ T := Finset.mem_sdiff.2 ⟨hjS, fun hT ↦ hjs (Finset.mem_filter.1 hT).2⟩
          simpa [X', hjs] using h0 j hjST
    have hprod_eq : (∏ j ∈ S, P (X' j ⁻¹' sets j)) = ∏ j ∈ T, P (X j ⁻¹' sets j) := by
      have hST : S = T ∪ (S \ T) := (Finset.union_sdiff_of_subset (Finset.filter_subset _ S)).symm
      rw [hST, Finset.prod_union Finset.disjoint_sdiff]
      have h1 : (∏ j ∈ T, P (X' j ⁻¹' sets j)) = ∏ j ∈ T, P (X j ⁻¹' sets j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [X', (Finset.mem_filter.1 hj).2]
      have h2 : (∏ j ∈ S \ T, P (X' j ⁻¹' sets j)) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hjs : j ∉ s := fun hjs ↦ (Finset.mem_sdiff.1 hj).2
          (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hj).1, hjs⟩)
        have hpre : X' j ⁻¹' sets j = Set.univ := by ext ω; simp [X', hjs, h0 j hj]
        rw [hpre, measure_univ]
      rw [h1, h2, mul_one]
    rw [hinter, hprod_eq]
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.1 h_indep) T (fun _ _ ↦ trivial)
  · push Not at h0
    obtain ⟨j₀, hj₀ST, hj₀_not⟩ := h0
    have hj₀S : j₀ ∈ S := (Finset.mem_sdiff.1 hj₀ST).1
    have hj₀s : j₀ ∉ s := fun hjs ↦
      (Finset.mem_sdiff.1 hj₀ST).2 (Finset.mem_filter.2 ⟨hj₀S, hjs⟩)
    have hpre0 : X' j₀ ⁻¹' sets j₀ = ∅ := by ext ω; simp [X', hj₀s, hj₀_not]
    have hinter_empty : (⋂ j ∈ S, X' j ⁻¹' sets j) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_empty_iff_false, iff_false]
      intro h
      have hmem := h j₀ hj₀S
      rw [hpre0] at hmem
      exact hmem
    rw [hinter_empty, measure_empty, Finset.prod_eq_zero hj₀S (by rw [hpre0, measure_empty])]

private lemma exists_twoPointMixture_finset_sum {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℕ}
    (h_indep : iIndepFun X P) (h_meas : ∀ j ∈ s, Measurable (X j)) :
    let δ : ι → ℝ := fun j ↦ min (1 / 2 : ℝ) (1 - unitShiftTvDist (P.map (X j)) / 2)
    ∃ ρ : Finset ι → Measure ℕ, (∀ u ∈ s.powerset, IsProbabilityMeasure (ρ u)) ∧
      P.map (fun ω ↦ ∑ j ∈ s, X j ω) =
        ∑ u ∈ s.powerset,
          ((∏ j ∈ u, ENNReal.ofReal (δ j)) * (∏ j ∈ s \ u, ENNReal.ofReal (1 - δ j))) •
            (ρ u ∗ fairBernoulliMeasure.convolutionPower u.card) := by
  intro δ
  obtain ⟨hindep', hmeas'⟩ := iIndepFun_piecewise_zero s h_indep h_meas
  let X' : ι → Ω → ℕ := fun j ω ↦ if j ∈ s then X j ω else 0
  have hsum_eq : (fun ω ↦ ∑ j ∈ s, X j ω) = fun ω ↦ ∑ j ∈ s, X' j ω := by
    ext ω; exact Finset.sum_congr rfl fun j hj ↦ by simp [X', hj]
  rw [hsum_eq]
  suffices h : ∀ t : Finset ι, t ⊆ s →
      ∃ ρ : Finset ι → Measure ℕ, (∀ u ∈ t.powerset, IsProbabilityMeasure (ρ u)) ∧
        P.map (fun ω ↦ ∑ j ∈ t, X' j ω) =
          ∑ u ∈ t.powerset,
            ((∏ j ∈ u, ENNReal.ofReal (δ j)) * (∏ j ∈ t \ u, ENNReal.ofReal (1 - δ j))) •
              (ρ u ∗ fairBernoulliMeasure.convolutionPower u.card) from h s (Finset.Subset.refl s)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ ↦ Measure.dirac 0, fun _ _ ↦ inferInstance, ?_⟩
    simp [Measure.map_const, measure_univ]
  | @insert a t ha ih =>
    intro hat
    have has : a ∈ s := hat (Finset.mem_insert_self a t)
    have hts : t ⊆ s := fun j hj ↦ hat (Finset.mem_insert_of_mem hj)
    obtain ⟨ρt, hρt_prob, hρt_eq⟩ := ih hts
    have hXa_eq : P.map (X' a) = P.map (X a) := by congr 1; ext ω; simp [X', has]
    have hXa_aemeas : AEMeasurable (X a) P := (h_meas a has).aemeasurable
    have hXa_prob : IsProbabilityMeasure (P.map (X a)) := inferInstance
    obtain ⟨μ₀, ν, hμ₀_prob, hν_prob, hdecomp⟩ :=
      exists_twoPointMixture_of_unitShiftTvDist (P.map (X a))
    have hδa_eq : min (1 / 2 : ℝ) (1 - unitShiftTvDist (P.map (X a)) / 2) = δ a := rfl
    rw [hδa_eq] at hdecomp
    have hmap_add :
        P.map (fun ω ↦ ∑ j ∈ insert a t, X' j ω) =
          P.map (X' a) ∗ P.map (fun ω ↦ ∑ j ∈ t, X' j ω) := by
      have hind_sum : IndepFun (∑ j ∈ t, X' j) (X' a) P :=
        hindep'.indepFun_finsetSum_of_notMem hmeas' ha
      have hlaw_sum : HasLaw (∑ j ∈ t, X' j) (P.map (fun ω ↦ ∑ j ∈ t, X' j ω)) P := by
        have hfun : (∑ j ∈ t, X' j) = fun ω ↦ ∑ j ∈ t, X' j ω := by ext ω; simp
        rw [hfun]
        exact hasLaw_map (Finset.measurable_sum t fun j _ ↦ hmeas' j).aemeasurable
      have hlaw_a : HasLaw (X' a) (P.map (X' a)) P := hasLaw_map (hmeas' a).aemeasurable
      have hlaw_both := hind_sum.symm.hasLaw_add hlaw_a hlaw_sum
      have hfun_eq : (fun ω ↦ ∑ j ∈ insert a t, X' j ω) = X' a + ∑ j ∈ t, X' j := by
        ext ω; simp [Finset.sum_insert ha]
      rw [hfun_eq]
      exact hlaw_both.map_eq
    let c₀ : ℝ≥0∞ := ENNReal.ofReal (1 - δ a)
    let c₁ : ℝ≥0∞ := ENNReal.ofReal (δ a)
    let w : Finset ι → ℝ≥0∞ := fun u ↦
      (∏ j ∈ u, ENNReal.ofReal (δ j)) * (∏ j ∈ t \ u, ENNReal.ofReal (1 - δ j))
    let σ : Finset ι → Measure ℕ := fun u ↦ ρt u ∗ fairBernoulliMeasure.convolutionPower u.card
    have hσ_sfinite : ∀ u : t.powerset, SFinite (w u.val • σ u.val) := fun _ ↦ inferInstance
    have hsmul_sum : ∀ (c : ℝ≥0∞) (f : t.powerset → Measure ℕ),
        c • Measure.sum f = Measure.sum fun u ↦ c • f u := by
      intro c f; ext A hA
      simp only [smul_apply, Measure.sum_apply _ hA, smul_eq_mul, tsum_fintype, Finset.mul_sum]
    have hconv_expand :
        P.map (fun ω ↦ ∑ j ∈ insert a t, X' j ω) =
          (∑ u ∈ t.powerset,
            (c₀ * w u) • ((μ₀ ∗ ρt u) ∗ fairBernoulliMeasure.convolutionPower u.card)) +
            ∑ u ∈ t.powerset,
              (c₁ * w u) •
                ((ν ∗ ρt u) ∗ fairBernoulliMeasure.convolutionPower (insert a u).card) := by
      rw [hmap_add, hXa_eq, hdecomp, hρt_eq, Measure.add_conv]
      have hsum_coe :
          (∑ u ∈ t.powerset, w u • σ u) = Measure.sum fun u : t.powerset ↦ w u.val • σ u.val := by
        simpa [Measure.sum_fintype] using
          (Finset.sum_coe_sort t.powerset (fun u ↦ w u • σ u)).symm
      rw [hsum_coe, Measure.conv_smul_left, Measure.conv_smul_left,
        Measure.conv_sum, Measure.conv_sum, hsmul_sum, hsmul_sum,
        Measure.sum_fintype, Measure.sum_fintype]
      congr 1
      · rw [Finset.sum_coe_sort t.powerset (fun u ↦ c₀ • (μ₀ ∗ (w u • σ u)))]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have : IsProbabilityMeasure (ρt u) := hρt_prob u hu
        dsimp only [σ, w]
        rw [Measure.conv_comm μ₀ _, Measure.conv_smul_left,
          Measure.conv_comm _ μ₀, smul_smul, Measure.conv_assoc]
      · rw [Finset.sum_coe_sort t.powerset
          (fun u ↦ c₁ • ((ν ∗ fairBernoulliMeasure) ∗ (w u • σ u)))]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have : IsProbabilityMeasure (ρt u) := hρt_prob u hu
        have ha_u : a ∉ u := fun hau ↦ ha (Finset.mem_powerset.1 hu hau)
        dsimp only [σ, w]
        rw [Measure.conv_comm (ν ∗ fairBernoulliMeasure) _, Measure.conv_smul_left,
          Measure.conv_comm _ (ν ∗ fairBernoulliMeasure), smul_smul,
          Finset.card_insert_of_notMem ha_u, Measure.convolutionPower_succ',
          ← Measure.conv_assoc, ← Measure.conv_assoc,
          Measure.conv_comm (ν ∗ fairBernoulliMeasure) (ρt u), ← Measure.conv_assoc,
          Measure.conv_comm (ρt u) ν]
    let ρ' : Finset ι → Measure ℕ := fun u ↦ if a ∈ u then ν ∗ ρt (u.erase a) else μ₀ ∗ ρt u
    refine ⟨ρ', ?_, ?_⟩
    · intro u hu
      have hu_sub : u ⊆ insert a t := Finset.mem_powerset.1 hu
      by_cases hau : a ∈ u
      · have herase : u.erase a ∈ t.powerset := Finset.mem_powerset.2 fun j hj ↦ by
          rcases Finset.mem_insert.1 (hu_sub (Finset.mem_erase.1 hj).2) with rfl | hjt
          · exact absurd rfl (Finset.mem_erase.1 hj).1
          · exact hjt
        have : IsProbabilityMeasure (ρt (u.erase a)) := hρt_prob _ herase
        simp only [ρ', hau, ↓reduceIte]; infer_instance
      · have hut : u ∈ t.powerset := Finset.mem_powerset.2 fun j hj ↦ by
          rcases Finset.mem_insert.1 (hu_sub hj) with rfl | hjt
          · exact absurd hj hau
          · exact hjt
        have : IsProbabilityMeasure (ρt u) := hρt_prob _ hut
        simp only [ρ', hau, ↓reduceIte]; infer_instance
    · rw [hconv_expand, Finset.powerset_insert, Finset.sum_union]
      · congr 1
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hau : a ∉ u := fun hau ↦ ha (Finset.mem_powerset.1 hu hau)
          have hsdiff : insert a t \ u = insert a (t \ u) := Finset.insert_sdiff_of_notMem t hau
          have ha_sdiff : a ∉ t \ u := fun h ↦ ha (Finset.mem_sdiff.1 h).1
          simp only [ρ', hau, ↓reduceIte, hsdiff, Finset.prod_insert ha_sdiff, c₀, w]; ring_nf
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hau : a ∉ u := fun hau ↦ ha (Finset.mem_powerset.1 hu hau)
            have ha_ins : a ∈ insert a u := Finset.mem_insert_self a u
            have herase : (insert a u).erase a = u := Finset.erase_insert hau
            have hsdiff : insert a t \ insert a u = t \ u := by
              ext j; by_cases hj : j = a <;> simp [hj, ha]
            simp only [ρ', ha_ins, ↓reduceIte, herase, hsdiff, Finset.prod_insert hau, c₁, w]
            ring_nf
          · intro u₁ hu₁ u₂ hu₂ heq
            have ha₁ : a ∉ u₁ := fun hau ↦ ha (Finset.mem_powerset.1 hu₁ hau)
            have ha₂ : a ∉ u₂ := fun hau ↦ ha (Finset.mem_powerset.1 hu₂ hau)
            rw [← Finset.erase_insert ha₁, heq, Finset.erase_insert ha₂]
      · refine Finset.disjoint_left.2 fun u hu₁ hu₂ ↦ ?_
        obtain ⟨u', _, rfl⟩ := Finset.mem_image.1 hu₂
        exact ha (Finset.mem_powerset.1 hu₁ (Finset.mem_insert_self a u'))

/-- Brown–Phillips total-variation smoothness inequality for finite sums of independent
`ℕ`-valued random variables (`2 * d_{TV} ≤ 2 * √(2 / π) * (1 / 4 + ∑ δ_j)^{-1/2}`). -/
theorem unitShiftTvDist_map_sum_le {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℕ}
    (h_indep : iIndepFun X P) (h_meas : ∀ j ∈ s, Measurable (X j)) :
    let δ : ι → ℝ := fun j ↦ min (1 / 2 : ℝ) (1 - unitShiftTvDist (P.map (X j)) / 2)
    unitShiftTvDist (P.map (fun ω ↦ ∑ j ∈ s, X j ω)) ≤
      2 * Real.sqrt (2 / Real.pi) * Real.rpow (1 / 4 + ∑ j ∈ s, δ j) (-(1 / 2 : ℝ)) := by
  classical
  intro δ
  let S : ℝ := ∑ j ∈ s, δ j
  have hδ_bounds : ∀ j ∈ s, 0 ≤ δ j ∧ δ j ≤ 1 / 2 := by
    intro j hj
    have : AEMeasurable (X j) P := (h_meas j hj).aemeasurable
    have hle2 : unitShiftTvDist (P.map (X j)) ≤ 2 := unitShiftTvDist_le_two _
    refine ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j hj ↦ (hδ_bounds j hj).1
  have h14S_pos : 0 < 1 / 4 + S := by linarith
  obtain ⟨ρ, hρ_prob, hmix⟩ := exists_twoPointMixture_finset_sum s h_indep h_meas
  dsimp only at hmix
  rw [hmix]
  let W : Finset ι → ℝ≥0∞ := fun u ↦
    (∏ j ∈ u, ENNReal.ofReal (δ j)) * (∏ j ∈ s \ u, ENNReal.ofReal (1 - δ j))
  have hW_ne_top : ∀ u ∈ s.powerset, W u ≠ ⊤ := fun _ _ ↦
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
      (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
  have hW_toReal (u : Finset ι) (hu : u ∈ s.powerset) :
      (W u).toReal = (∏ j ∈ u, δ j) * (∏ j ∈ s \ u, (1 - δ j)) := by
    have hu_sub : u ⊆ s := Finset.mem_powerset.1 hu
    simp only [W, ENNReal.toReal_mul, ENNReal.toReal_prod]
    congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ ENNReal.toReal_ofReal (hδ_bounds j (hu_sub hj)).1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjs : j ∈ s := (Finset.mem_sdiff.1 hj).1
      exact ENNReal.toReal_ofReal (by linarith [(hδ_bounds j hjs).2])
  have hW_nonneg (u : Finset ι) : 0 ≤ (W u).toReal := ENNReal.toReal_nonneg
  have hmix_le :
      unitShiftTvDist (∑ u ∈ s.powerset,
        W u • (ρ u ∗ fairBernoulliMeasure.convolutionPower u.card)) ≤
        ∑ u ∈ s.powerset,
          (W u).toReal * unitShiftTvDist (fairBernoulliMeasure.convolutionPower u.card) := by
    refine (unitShiftTvDist_finset_sum_le s.powerset W hW_ne_top _ fun u hu ↦ ?_).trans
      (Finset.sum_le_sum fun u hu ↦ ?_)
    · have : IsProbabilityMeasure (ρ u) := hρ_prob u hu; infer_instance
    · have : IsProbabilityMeasure (ρ u) := hρ_prob u hu
      exact mul_le_mul_of_nonneg_left (unitShiftTvDist_conv_le_right _ _) (hW_nonneg u)
  have hcos_eq :
      (∑ u ∈ s.powerset,
        (W u).toReal * unitShiftTvDist (fairBernoulliMeasure.convolutionPower u.card)) =
        (4 / Real.pi) *
          ∫ θ in (0 : ℝ)..Real.pi,
            ((1 + Real.cos θ) / 2) * ∏ j ∈ s, (1 - δ j * (1 - Real.cos θ)) := by
    have hterm_eq :
        (∑ u ∈ s.powerset,
          (W u).toReal * unitShiftTvDist (fairBernoulliMeasure.convolutionPower u.card)) =
          ∑ u ∈ s.powerset,
            (W u).toReal *
              ((4 / Real.pi) *
                ∫ θ in (0 : ℝ)..Real.pi, ((1 + Real.cos θ) / 2) * (Real.cos θ) ^ u.card) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [unitShiftTvDist_convolutionPower_fairBernoulliMeasure,
        choose_half_mul_two_pow_eq_integral_cos]
      ring
    have hsum_int :
        (∑ u ∈ s.powerset,
          (W u).toReal *
            ((4 / Real.pi) *
              ∫ θ in (0 : ℝ)..Real.pi, ((1 + Real.cos θ) / 2) * (Real.cos θ) ^ u.card)) =
          (4 / Real.pi) *
            ∫ θ in (0 : ℝ)..Real.pi,
              ∑ u ∈ s.powerset,
                (W u).toReal * (((1 + Real.cos θ) / 2) * (Real.cos θ) ^ u.card) := by
      have hint : ∀ u ∈ s.powerset,
          IntervalIntegrable
            (fun θ ↦ (W u).toReal * (((1 + Real.cos θ) / 2) * (Real.cos θ) ^ u.card))
            volume 0 Real.pi := fun u _ ↦
        (by fun_prop : Continuous fun θ ↦
          (W u).toReal * (((1 + Real.cos θ) / 2) * (Real.cos θ) ^ u.card)).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]; ring
    have hprod_id (θ : ℝ) :
        (∑ u ∈ s.powerset, (W u).toReal * (((1 + Real.cos θ) / 2) * (Real.cos θ) ^ u.card)) =
          ((1 + Real.cos θ) / 2) * ∏ j ∈ s, (1 - δ j * (1 - Real.cos θ)) := by
      have h1 :
          (∑ u ∈ s.powerset, (W u).toReal * (Real.cos θ) ^ u.card) =
            ∑ u ∈ s.powerset, (∏ j ∈ u, (δ j * Real.cos θ)) * (∏ j ∈ s \ u, (1 - δ j)) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [hW_toReal u hu, Finset.prod_mul_distrib, Finset.prod_const]; ring
      have h2 :
          (∑ u ∈ s.powerset, (W u).toReal * (Real.cos θ) ^ u.card) =
            ∏ j ∈ s, (1 - δ j * (1 - Real.cos θ)) := by
        rw [h1, ← Finset.prod_add (fun j ↦ δ j * Real.cos θ) (fun j ↦ 1 - δ j)]
        refine Finset.prod_congr rfl fun j _ ↦ by ring
      calc
        (∑ u ∈ s.powerset, (W u).toReal * (((1 + Real.cos θ) / 2) * (Real.cos θ) ^ u.card))
            = ∑ u ∈ s.powerset,
                ((1 + Real.cos θ) / 2) * ((W u).toReal * (Real.cos θ) ^ u.card) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ((1 + Real.cos θ) / 2) * ∑ u ∈ s.powerset, (W u).toReal * (Real.cos θ) ^ u.card := by
              rw [Finset.mul_sum]
        _ = ((1 + Real.cos θ) / 2) * ∏ j ∈ s, (1 - δ j * (1 - Real.cos θ)) := by rw [h2]
    rw [hterm_eq, hsum_int]
    simp_rw [hprod_id]
  have hhalf_angle :
      (4 / Real.pi) *
          (∫ θ in (0 : ℝ)..Real.pi,
            ((1 + Real.cos θ) / 2) * ∏ j ∈ s, (1 - δ j * (1 - Real.cos θ))) =
        (8 / Real.pi) *
          ∫ x in (0 : ℝ)..(Real.pi / 2),
            (Real.cos x) ^ 2 * ∏ j ∈ s, (1 - 2 * δ j * (Real.sin x) ^ 2) := by
    let F : ℝ → ℝ := fun θ ↦ ((1 + Real.cos θ) / 2) * ∏ j ∈ s, (1 - δ j * (1 - Real.cos θ))
    have hcomp := intervalIntegral.integral_comp_mul_left F (c := (2 : ℝ))
      (a := 0) (b := Real.pi / 2) (by norm_num)
    have h2pi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    have h20 : (2 : ℝ) * 0 = 0 := by ring
    rw [h20, h2pi, smul_eq_mul] at hcomp
    have hF_eq : (fun x : ℝ ↦ F (2 * x)) =
        fun x : ℝ ↦ (Real.cos x) ^ 2 * ∏ j ∈ s, (1 - 2 * δ j * (Real.sin x) ^ 2) := by
      funext x
      have hcos2 : Real.cos (2 * x) = 2 * (Real.cos x) ^ 2 - 1 := by rw [Real.cos_two_mul]
      have hsin_cos : (Real.cos x) ^ 2 + (Real.sin x) ^ 2 = 1 := Real.cos_sq_add_sin_sq x
      have h1 : (1 + Real.cos (2 * x)) / 2 = (Real.cos x) ^ 2 := by linarith
      have h2 : 1 - Real.cos (2 * x) = 2 * (Real.sin x) ^ 2 := by linarith
      dsimp only [F]
      rw [h1, h2]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    have hint_eq : (∫ θ in (0 : ℝ)..Real.pi, F θ) =
        2 * ∫ x in (0 : ℝ)..(Real.pi / 2),
          (Real.cos x) ^ 2 * ∏ j ∈ s, (1 - 2 * δ j * (Real.sin x) ^ 2) := by
      have h := congr_arg (fun y : ℝ ↦ 2 * y) hcomp
      rw [hF_eq, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul] at h
      exact h.symm
    change (4 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, F θ) = _
    rw [hint_eq]; ring
  let b : ℝ := 2 * S + 1 / 2
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hexp_le :
      (∫ x in (0 : ℝ)..(Real.pi / 2),
          (Real.cos x) ^ 2 * ∏ j ∈ s, (1 - 2 * δ j * (Real.sin x) ^ 2)) ≤
        ∫ x in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-b * (Real.sin x) ^ 2) * Real.cos x := by
    have h0le : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    refine intervalIntegral.integral_mono_on h0le
      ((by fun_prop : Continuous fun x ↦
        (Real.cos x) ^ 2 * ∏ j ∈ s, (1 - 2 * δ j * (Real.sin x) ^ 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x ↦
        Real.exp (-b * (Real.sin x) ^ 2) * Real.cos x).intervalIntegrable _ _)
      fun x hx ↦ ?_
    have hcos_nn : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hsin_sq_nonneg : 0 ≤ (Real.sin x) ^ 2 := sq_nonneg _
    have hsin_sq_le : (Real.sin x) ^ 2 ≤ 1 := Real.sin_sq_le_one x
    have hcos_exp : Real.cos x ≤ Real.exp (-(1 / 2 : ℝ) * (Real.sin x) ^ 2) := by
      have hsq : (Real.cos x) ^ 2 ≤ (Real.exp (-(1 / 2 : ℝ) * (Real.sin x) ^ 2)) ^ 2 := by
        have hc2 : (Real.cos x) ^ 2 = 1 - (Real.sin x) ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
        have he2 : (Real.exp (-(1 / 2 : ℝ) * (Real.sin x) ^ 2)) ^ 2 =
            Real.exp (-((Real.sin x) ^ 2)) := by rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hc2, he2]
        linarith [Real.add_one_le_exp (-((Real.sin x) ^ 2))]
      exact (abs_le_of_sq_le_sq' hsq (Real.exp_nonneg _)).2
    have hfac_nn : ∀ j ∈ s, 0 ≤ 1 - 2 * δ j * (Real.sin x) ^ 2 := fun j hj ↦ by
      have h1 : 2 * δ j * (Real.sin x) ^ 2 ≤ (2 * (1 / 2)) * 1 :=
        mul_le_mul (by linarith [(hδ_bounds j hj).2]) hsin_sq_le hsin_sq_nonneg (by norm_num)
      linarith
    have hprod_le :
        (∏ j ∈ s, (1 - 2 * δ j * (Real.sin x) ^ 2)) ≤
          ∏ j ∈ s, Real.exp (-(2 * δ j * (Real.sin x) ^ 2)) :=
      Finset.prod_le_prod₀ hfac_nn fun j _ ↦ by
        linarith [Real.add_one_le_exp (-(2 * δ j * (Real.sin x) ^ 2))]
    have hexp_prod :
        (∏ j ∈ s, Real.exp (-(2 * δ j * (Real.sin x) ^ 2))) =
          Real.exp (-2 * S * (Real.sin x) ^ 2) := by
      rw [← Real.exp_sum]
      congr 1; simp only [S, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    have hcomb :
        Real.exp (-(1 / 2 : ℝ) * (Real.sin x) ^ 2) * Real.exp (-2 * S * (Real.sin x) ^ 2) =
          Real.exp (-b * (Real.sin x) ^ 2) := by rw [← Real.exp_add]; congr 1; dsimp only [b]; ring
    calc
      (Real.cos x) ^ 2 * ∏ j ∈ s, (1 - 2 * δ j * (Real.sin x) ^ 2)
          = (Real.cos x * ∏ j ∈ s, (1 - 2 * δ j * (Real.sin x) ^ 2)) * Real.cos x := by ring
      _ ≤ (Real.exp (-(1 / 2 : ℝ) * (Real.sin x) ^ 2) *
            Real.exp (-2 * S * (Real.sin x) ^ 2)) * Real.cos x := by
          refine mul_le_mul_of_nonneg_right ?_ hcos_nn
          exact mul_le_mul hcos_exp (hprod_le.trans_eq hexp_prod)
            (Finset.prod_nonneg hfac_nn) (Real.exp_nonneg _)
      _ = Real.exp (-b * (Real.sin x) ^ 2) * Real.cos x := by rw [hcomb]
  have hsubst :
      (∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-b * (Real.sin x) ^ 2) * Real.cos x) =
        ∫ t in (0 : ℝ)..1, Real.exp (-b * t ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := 0) (b := Real.pi / 2)
      (f := Real.sin) (f' := Real.cos) (g := fun t ↦ Real.exp (-b * t ^ 2))
      (fun x _ ↦ Real.hasDerivAt_sin x) Real.continuous_cos.continuousOn
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
    simpa [Real.sin_zero, Real.sin_pi_div_two] using hcomp
  have hgauss_le :
      (∫ t in (0 : ℝ)..1, Real.exp (-b * t ^ 2)) ≤ Real.sqrt (Real.pi / b) / 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hmono :
        (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-b * t ^ 2)) ≤
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-b * t ^ 2) :=
      setIntegral_mono_set (integrable_exp_neg_mul_sq hb_pos).integrableOn
        (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
        (Filter.Eventually.of_forall fun _ ht ↦ ht.1)
    exact hmono.trans_eq (integral_gaussian_Ioi b)
  have hfinal_eq :
      (8 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) =
        2 * Real.sqrt (2 / Real.pi) * Real.rpow (1 / 4 + S) (-(1 / 2 : ℝ)) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hb_eq : b = 2 * (1 / 4 + S) := by dsimp only [b]; ring
    change (8 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) =
      2 * Real.sqrt (2 / Real.pi) * (1 / 4 + S) ^ (-(1 / 2 : ℝ))
    rw [Real.rpow_neg h14S_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
      mul_assoc (2 : ℝ), ← Real.sqrt_mul (by positivity), hb_eq]
    have hdiv_eq : Real.pi / (2 * (1 / 4 + S)) =
        (Real.pi / 2) ^ 2 * (2 / Real.pi * (1 / 4 + S)⁻¹) := by
      field_simp [hpi_pos.ne', h14S_pos.ne']
    rw [hdiv_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    field_simp [hpi_pos.ne']; ring
  calc
    unitShiftTvDist
        (∑ u ∈ s.powerset, W u • (ρ u ∗ fairBernoulliMeasure.convolutionPower u.card))
        ≤ ∑ u ∈ s.powerset,
            (W u).toReal * unitShiftTvDist (fairBernoulliMeasure.convolutionPower u.card) :=
          hmix_le
    _ = (8 / Real.pi) *
          ∫ x in (0 : ℝ)..(Real.pi / 2),
            (Real.cos x) ^ 2 * ∏ j ∈ s, (1 - 2 * δ j * (Real.sin x) ^ 2) :=
          hcos_eq.trans hhalf_angle
    _ ≤ (8 / Real.pi) *
          ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-b * (Real.sin x) ^ 2) * Real.cos x :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (8 / Real.pi) * ∫ t in (0 : ℝ)..1, Real.exp (-b * t ^ 2) := by rw [hsubst]
    _ ≤ (8 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) :=
          mul_le_mul_of_nonneg_left hgauss_le (by positivity)
    _ = 2 * Real.sqrt (2 / Real.pi) * Real.rpow (1 / 4 + S) (-(1 / 2 : ℝ)) := hfinal_eq

end ProbabilityTheory
