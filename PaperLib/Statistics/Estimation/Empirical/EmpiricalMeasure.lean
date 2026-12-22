/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.GoodnessOfFit.ContinuousCrps
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Canonical Finite-Sample Empirical Measure

This module provides a universe-polymorphic `Measure`-valued empirical measure
`PaperLib.Statistics.sampleEmpiricalMeasure` on an arbitrary finite index type `ι` and measurable
space `α`, defined as the normalized sum of Dirac point masses:
`((Fintype.card ι : ℝ≥0∞)⁻¹) • ∑ i : ι, Measure.dirac (x i)`.

It bridges directly to the canonical `TauCeti` empirical-measure family
(`TauCeti.Probability.empiricalFiniteMeasure`, `TauCeti.Probability.empiricalMeasureOfFintype`,
`TauCeti.Probability.empiricalMeasure`) and the finset-indexed real empirical measure
`Statistics.empiricalMeasure`, while exposing an ergonomic `Measure α` API covering probability and
finite measure instances, set evaluation (both `ℝ≥0∞` and `Measure.real`), Bochner and Lebesgue
integration, pushforward, permutation/multiset invariance, concatenation mixtures, measurability,
and exact finite-sample expectation, covariance, and variance identities for identically
distributed and pairwise independent samples.

## Main definitions

* `PaperLib.Statistics.sampleEmpiricalMeasure` — the empirical measure
  `(Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, δ_{x i}` of a finite sample `x : ι → α`.

## Main results

* `PaperLib.Statistics.sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure`,
  `PaperLib.Statistics.sampleEmpiricalMeasure_eq_tauCeti_empiricalMeasureOfFintype`,
  `PaperLib.Statistics.sampleEmpiricalMeasure_eq_empiricalMeasure` — canonical bridges to `TauCeti`
  and `Statistics.empiricalMeasure`.
* `PaperLib.Statistics.instIsProbabilityMeasureSampleEmpiricalMeasure` — probability measure
  instance when `[Nonempty ι]`.
* `PaperLib.Statistics.sampleEmpiricalMeasure_apply`,
  `PaperLib.Statistics.sampleEmpiricalMeasure_real_apply`,
  `PaperLib.Statistics.sampleEmpiricalMeasure_real_apply_eq_card_div` — empirical frequency
  evaluation.
* `PaperLib.Statistics.integral_sampleEmpiricalMeasure`,
  `PaperLib.Statistics.lintegral_sampleEmpiricalMeasure`,
  `PaperLib.Statistics.map_sampleEmpiricalMeasure`,
  `PaperLib.Statistics.sampleEmpiricalMeasure_comp_equiv` — integration, pushforward, and
  permutation invariance.
* `PaperLib.Statistics.expectation_sampleEmpiricalMeasure_apply`,
  `PaperLib.Statistics.covariance_sampleEmpiricalMeasure_apply`,
  `PaperLib.Statistics.variance_sampleEmpiricalMeasure_apply` — exact finite-sample unbiasedness,
  covariance, and variance for identically distributed and pairwise independent samples.
* `PaperLib.Statistics.expectation_integral_sampleEmpiricalMeasure`,
  `PaperLib.Statistics.variance_integral_sampleEmpiricalMeasure` — unbiasedness and variance
  reduction for empirical averages of measurable observables.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics*, Springer Series in Statistics, Springer-Verlag, New York, 1996.
  DOI: 10.1007/978-1-4757-2545-2.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer Nature Switzerland, 2021.
  DOI: 10.1007/978-3-030-61871-1.
* Orion Ciftja, Adrien Guénard, Nefton Pali, *On the distribution of charges in a conducting
  needle*, arXiv:2509.24029 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.Statistics

variable {ι ι' α β Ω E : Type*} [Fintype ι] [Fintype ι'] [MeasurableSpace α]

/-- The empirical measure `(Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i : ι, Measure.dirac (x i)` of a finite
sample `x : ι → α` on an arbitrary measurable space `α`.

Values are counted with multiplicity. When `[Nonempty ι]`, this is a probability measure on `α`;
when `[IsEmpty ι]`, it is the zero measure. -/
def sampleEmpiricalMeasure (x : ι → α) : Measure α :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i : ι, Measure.dirac (x i)

/-- Unfolding lemma for `sampleEmpiricalMeasure`. -/
lemma sampleEmpiricalMeasure_def (x : ι → α) :
    sampleEmpiricalMeasure x = (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i : ι, Measure.dirac (x i) := by
  rfl

/-- `sampleEmpiricalMeasure` agrees with the underlying measure of
`TauCeti.Probability.empiricalFiniteMeasure`. -/
theorem sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure (x : ι → α) :
    sampleEmpiricalMeasure x = (TauCeti.Probability.empiricalFiniteMeasure x : Measure α) := by
  rw [sampleEmpiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    Finset.smul_sum]

/-- For a nonempty sample, `sampleEmpiricalMeasure` agrees with the underlying measure of
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem sampleEmpiricalMeasure_eq_tauCeti_empiricalMeasureOfFintype [Nonempty ι] (x : ι → α) :
    sampleEmpiricalMeasure x = (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  rw [sampleEmpiricalMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    Finset.smul_sum]

/-- For a prefix `Fin (n + 1)` of a sequence `x : ℕ → α`, `sampleEmpiricalMeasure` agrees with
`TauCeti.Probability.empiricalMeasure`. -/
theorem sampleEmpiricalMeasure_fin_succ (x : ℕ → α) (n : ℕ) :
    sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ x i) =
      (TauCeti.Probability.empiricalMeasure x n : Measure α) := by
  rw [sampleEmpiricalMeasure_def, TauCeti.Probability.empiricalMeasure_toMeasure,
    Fintype.card_fin, Finset.smul_sum]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i)) (n + 1)

/-- Bridge between `sampleEmpiricalMeasure` on `ℝ` and the finset-indexed
`Statistics.empiricalMeasure` over `Finset.univ`. -/
theorem sampleEmpiricalMeasure_eq_empiricalMeasure (u : ι → ℝ) :
    sampleEmpiricalMeasure u = _root_.Statistics.empiricalMeasure Finset.univ u := by
  rw [sampleEmpiricalMeasure_def, _root_.Statistics.empiricalMeasure_def, Finset.card_univ]

/-- The empirical measure of an empty sample is zero. -/
@[simp, grind =]
lemma sampleEmpiricalMeasure_of_isEmpty [IsEmpty ι] (x : ι → α) :
    sampleEmpiricalMeasure x = 0 := by
  simp [sampleEmpiricalMeasure_def]

/-- Scaling the empirical measure by the sample size recovers the sum of Dirac masses. -/
theorem card_smul_sampleEmpiricalMeasure (x : ι → α) :
    (Fintype.card ι : ℝ≥0∞) • sampleEmpiricalMeasure x = ∑ i : ι, Measure.dirac (x i) := by
  rw [sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure]
  exact TauCeti.Probability.card_smul_empiricalFiniteMeasure x

/-- Every finite-sample empirical measure is a finite measure. -/
instance instIsFiniteMeasureSampleEmpiricalMeasure (x : ι → α) :
    IsFiniteMeasure (sampleEmpiricalMeasure x) := by
  rw [sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure]
  exact (TauCeti.Probability.empiricalFiniteMeasure x).property

/-- The empirical measure of a nonempty finite sample is a probability measure. -/
instance instIsProbabilityMeasureSampleEmpiricalMeasure [Nonempty ι] (x : ι → α) :
    IsProbabilityMeasure (sampleEmpiricalMeasure x) := by
  rw [sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure]
  exact TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure x

/-- The empirical measure of a constant nonempty sample is the Dirac mass at that point. -/
@[simp]
theorem sampleEmpiricalMeasure_const [Nonempty ι] (a : α) :
    sampleEmpiricalMeasure (fun _ : ι ↦ a) = Measure.dirac a := by
  rw [sampleEmpiricalMeasure_def, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel (by simp) (by simp),
    one_smul]

/-- Evaluation of `sampleEmpiricalMeasure` on a measurable set equals the normalized sum of
indicators. -/
theorem sampleEmpiricalMeasure_apply (x : ι → α) {s : Set α} (hs : MeasurableSet s) :
    sampleEmpiricalMeasure x s =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i : ι, s.indicator (1 : α → ℝ≥0∞) (x i) := by
  rw [sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure]
  exact TauCeti.Probability.empiricalFiniteMeasure_apply hs

/-- Real-valued evaluation of `sampleEmpiricalMeasure` on a measurable set equals the normalized
sum of real indicators. -/
theorem sampleEmpiricalMeasure_real_apply (x : ι → α) {s : Set α} (hs : MeasurableSet s) :
    (sampleEmpiricalMeasure x).real s =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, s.indicator (1 : α → ℝ) (x i) := by
  rw [Measure.real, sampleEmpiricalMeasure_apply x hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i ∈ s <;> simp [hi]
  · intro i _
    by_cases hi : x i ∈ s <;> simp [hi]

/-- Real-valued evaluation of `sampleEmpiricalMeasure` on a measurable set equals the empirical
frequency count divided by the sample size. -/
theorem sampleEmpiricalMeasure_real_apply_eq_card_div (x : ι → α) {s : Set α}
    (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    (sampleEmpiricalMeasure x).real s =
      ((Finset.univ.filter fun i : ι ↦ x i ∈ s).card : ℝ) / (Fintype.card ι : ℝ) := by
  rw [sampleEmpiricalMeasure_real_apply x hs, div_eq_inv_mul]
  congr 1
  simp [Set.indicator_apply, Finset.sum_boole]

/-- Bochner integration against `sampleEmpiricalMeasure` is the sample average over `ι`. -/
theorem integral_sampleEmpiricalMeasure [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : ι → α) {f : α → E} (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(sampleEmpiricalMeasure x) = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, f (x i) := by
  rw [sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure]
  exact TauCeti.Probability.integral_empiricalFiniteMeasure hf

/-- When singletons in `α` are measurable, Bochner integration against `sampleEmpiricalMeasure`
requires no measurability hypothesis on the integrand. -/
theorem integral_sampleEmpiricalMeasure_of_measurableSingletonClass [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x : ι → α) (f : α → E) :
    ∫ y, f y ∂(sampleEmpiricalMeasure x) = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, f (x i) := by
  rw [sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure]
  exact TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass f

/-- Lebesgue integration against `sampleEmpiricalMeasure` is the normalized sum of values. -/
theorem lintegral_sampleEmpiricalMeasure (x : ι → α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(sampleEmpiricalMeasure x) = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i : ι, f (x i) := by
  rw [sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure]
  exact TauCeti.Probability.lintegral_empiricalFiniteMeasure hf

/-- Pushing `sampleEmpiricalMeasure` forward along a measurable map yields the empirical measure of
the mapped sample. -/
@[simp, grind =]
theorem map_sampleEmpiricalMeasure [MeasurableSpace β] {f : α → β} (hf : Measurable f)
    (x : ι → α) :
    (sampleEmpiricalMeasure x).map f = sampleEmpiricalMeasure (f ∘ x) := by
  rw [sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure,
    sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure,
    ← FiniteMeasure.toMeasure_map, TauCeti.Probability.map_empiricalFiniteMeasure hf]

/-- Permutation (reindexing) invariance of `sampleEmpiricalMeasure`. -/
@[simp, grind =]
theorem sampleEmpiricalMeasure_comp_equiv (e : ι' ≃ ι) (x : ι → α) :
    sampleEmpiricalMeasure (x ∘ e) = sampleEmpiricalMeasure x := by
  rw [sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure,
    sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure,
    TauCeti.Probability.empiricalFiniteMeasure_comp_equiv]

/-- Multiset invariance: two samples with the same multiset of values induce the same empirical
measure. -/
theorem sampleEmpiricalMeasure_eq_of_map_univ_val_eq {x : ι → α} {y : ι' → α}
    (h : (Finset.univ : Finset ι).val.map x = (Finset.univ : Finset ι').val.map y) :
    sampleEmpiricalMeasure x = sampleEmpiricalMeasure y := by
  rw [sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure,
    sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure,
    TauCeti.Probability.empiricalFiniteMeasure_eq_of_map_univ_val_eq h]

/-- The empirical measure of a concatenated sample `Sum.elim x y` is the size-weighted mixture of
the empirical measures of `x` and `y`. -/
theorem sampleEmpiricalMeasure_sumElim (x : ι → α) (y : ι' → α) :
    sampleEmpiricalMeasure (Sum.elim x y) =
      (((Fintype.card ι : ℝ≥0) / (Fintype.card ι + Fintype.card ι') : ℝ≥0) : ℝ≥0∞) •
          sampleEmpiricalMeasure x +
        (((Fintype.card ι' : ℝ≥0) / (Fintype.card ι + Fintype.card ι') : ℝ≥0) : ℝ≥0∞) •
          sampleEmpiricalMeasure y := by
  rw [sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure,
    sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure,
    sampleEmpiricalMeasure_eq_tauCeti_empiricalFiniteMeasure,
    TauCeti.Probability.empiricalFiniteMeasure_sumElim]
  rfl

/-- For a fixed measurable set `s`, the empirical frequency `x ↦ (sampleEmpiricalMeasure x).real s`
is measurable on `ι → α`. -/
theorem measurable_sampleEmpiricalMeasure_real_apply {s : Set α} (hs : MeasurableSet s) :
    Measurable (fun x : ι → α ↦ (sampleEmpiricalMeasure x).real s) := by
  simp_rw [sampleEmpiricalMeasure_real_apply _ hs]
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator hs).comp (measurable_pi_apply i)

section Moments

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma memLp_indicator_comp {X : Ω → α}
    (hX : Measurable X) {s : Set α} (hs : MeasurableSet s) :
    MemLp (fun ω ↦ s.indicator (1 : α → ℝ) (X ω)) 2 μ := by
  refine MemLp.of_bound ((measurable_const.indicator hs).comp hX).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  by_cases h : X ω ∈ s <;> simp [h]

omit [IsProbabilityMeasure μ] in
private lemma integral_indicator_comp {Q : Measure α} {X : Ω → α}
    (hX : Measurable X) (hmap : μ.map X = Q) {s : Set α} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (1 : α → ℝ) (X ω) ∂μ = Q.real s := by
  have h1 : (fun ω ↦ s.indicator (1 : α → ℝ) (X ω)) = (X ⁻¹' s).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases h : X ω ∈ s <;> simp [h]
  rw [h1, integral_indicator_one (hX hs), Measure.real_def, Measure.real_def,
    ← Measure.map_apply hX hs, hmap]

private lemma covariance_indicator_comp {Q : Measure α} {X : Ω → α}
    (hX : Measurable X) (hmap : μ.map X = Q) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    cov[fun ω ↦ s.indicator (1 : α → ℝ) (X ω),
        fun ω ↦ t.indicator (1 : α → ℝ) (X ω); μ] =
      Q.real (s ∩ t) - Q.real s * Q.real t := by
  have hms : MemLp (fun ω ↦ s.indicator (1 : α → ℝ) (X ω)) 2 μ :=
    memLp_indicator_comp hX hs
  have hmt : MemLp (fun ω ↦ t.indicator (1 : α → ℝ) (X ω)) 2 μ :=
    memLp_indicator_comp hX ht
  rw [covariance_eq_sub hms hmt]
  have hprod : ((fun ω ↦ s.indicator (1 : α → ℝ) (X ω)) *
      fun ω ↦ t.indicator (1 : α → ℝ) (X ω)) =
      fun ω ↦ (s ∩ t).indicator (1 : α → ℝ) (X ω) := by
    ext ω
    by_cases h1 : X ω ∈ s <;> by_cases h2 : X ω ∈ t <;> simp [h1, h2]
  rw [hprod, integral_indicator_comp hX hmap (hs.inter ht),
    integral_indicator_comp hX hmap hs, integral_indicator_comp hX hmap ht]

/-- **Unbiasedness of empirical frequencies.** For identically distributed measurable samples
`X : ι → Ω → α` with common marginal law `Q`, the expected empirical measure of any measurable
set `s` equals `Q.real s`. -/
theorem expectation_sampleEmpiricalMeasure_apply [Nonempty ι] {Q : Measure α}
    {X : ι → Ω → α} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    {s : Set α} (hs : MeasurableSet s) :
    ∫ ω, (sampleEmpiricalMeasure (fun i ↦ X i ω)).real s ∂μ = Q.real s := by
  simp_rw [sampleEmpiricalMeasure_real_apply _ hs]
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [fun i ↦ integral_indicator_comp (hX i) (hmap i) hs]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  · intro i _
    exact (memLp_indicator_comp (hX i) hs).integrable one_le_two

/-- **Exact finite-sample covariance of empirical frequencies.** For pairwise independent,
identically distributed measurable samples `X : ι → Ω → α` with common marginal law `Q`, the
covariance of empirical frequencies on measurable sets `s` and `t` is
`(Q.real (s ∩ t) - Q.real s * Q.real t) / Fintype.card ι`. -/
theorem covariance_sampleEmpiricalMeasure_apply {Q : Measure α}
    {X : ι → Ω → α} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    cov[fun ω ↦ (sampleEmpiricalMeasure (fun i ↦ X i ω)).real s,
        fun ω ↦ (sampleEmpiricalMeasure (fun i ↦ X i ω)).real t; μ] =
      (Q.real (s ∩ t) - Q.real s * Q.real t) / (Fintype.card ι : ℝ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  simp_rw [sampleEmpiricalMeasure_real_apply _ hs, sampleEmpiricalMeasure_real_apply _ ht]
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_fun_sum
      (fun i ↦ memLp_indicator_comp (hX i) hs)
      (fun j ↦ memLp_indicator_comp (hX j) ht)]
  have hoff : ∀ i j : ι, i ≠ j →
      cov[fun ω ↦ s.indicator (1 : α → ℝ) (X i ω),
          fun ω ↦ t.indicator (1 : α → ℝ) (X j ω); μ] = 0 := by
    intro i j hij
    have hcomp : IndepFun (fun ω ↦ s.indicator (1 : α → ℝ) (X i ω))
        (fun ω ↦ t.indicator (1 : α → ℝ) (X j ω)) μ :=
      (hindep hij).comp (measurable_const.indicator hs) (measurable_const.indicator ht)
    exact hcomp.covariance_eq_zero
      (memLp_indicator_comp (hX i) hs)
      (memLp_indicator_comp (hX j) ht)
  have hsum : ∑ i : ι, ∑ j : ι,
      cov[fun ω ↦ s.indicator (1 : α → ℝ) (X i ω),
          fun ω ↦ t.indicator (1 : α → ℝ) (X j ω); μ] =
      (Fintype.card ι : ℝ) * (Q.real (s ∩ t) - Q.real s * Q.real t) := by
    calc
      ∑ i : ι, ∑ j : ι,
          cov[fun ω ↦ s.indicator (1 : α → ℝ) (X i ω),
              fun ω ↦ t.indicator (1 : α → ℝ) (X j ω); μ]
          = ∑ i : ι, cov[fun ω ↦ s.indicator (1 : α → ℝ) (X i ω),
              fun ω ↦ t.indicator (1 : α → ℝ) (X i ω); μ] := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · intro j _ hji
              exact hoff i j hji.symm
            · intro hi
              exact (hi (Finset.mem_univ i)).elim
      _ = ∑ _i : ι, (Q.real (s ∩ t) - Q.real s * Q.real t) := by
            refine Finset.sum_congr rfl fun i _ ↦
              covariance_indicator_comp (hX i) (hmap i) hs ht
      _ = (Fintype.card ι : ℝ) * (Q.real (s ∩ t) - Q.real s * Q.real t) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

/-- **Exact finite-sample variance of empirical frequencies.** For pairwise independent,
identically distributed measurable samples `X : ι → Ω → α` with common marginal law `Q`, the
variance of `(sampleEmpiricalMeasure (fun i ↦ X i ω)).real s` is
`Q.real s * (1 - Q.real s) / Fintype.card ι`. -/
theorem variance_sampleEmpiricalMeasure_apply {Q : Measure α}
    {X : ι → Ω → α} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {s : Set α} (hs : MeasurableSet s) :
    Var[fun ω ↦ (sampleEmpiricalMeasure (fun i ↦ X i ω)).real s; μ] =
      Q.real s * (1 - Q.real s) / (Fintype.card ι : ℝ) := by
  rw [← covariance_self]
  · rw [covariance_sampleEmpiricalMeasure_apply hX hmap hindep hs hs, Set.inter_self]
    ring
  · exact ((measurable_sampleEmpiricalMeasure_real_apply hs).comp
      (measurable_pi_iff.mpr hX)).aemeasurable

/-- Universal variance upper bound `Var[P̂_n(s)] ≤ 1 / (4 |ι|)` for empirical frequencies. -/
theorem variance_sampleEmpiricalMeasure_apply_le {Q : Measure α}
    {X : ι → Ω → α} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {s : Set α} (hs : MeasurableSet s) :
    Var[fun ω ↦ (sampleEmpiricalMeasure (fun i ↦ X i ω)).real s; μ] ≤
      1 / (4 * (Fintype.card ι : ℝ)) := by
  rw [variance_sampleEmpiricalMeasure_apply hX hmap hindep hs]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp : Q.real s * (1 - Q.real s) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Q.real s - 1 / 2)]
  calc
    Q.real s * (1 - Q.real s) / (Fintype.card ι : ℝ)
        ≤ (1 / 4) / (Fintype.card ι : ℝ) :=
          div_le_div_of_nonneg_right hp hcard.le
    _ = 1 / (4 * (Fintype.card ι : ℝ)) := by ring

omit [IsProbabilityMeasure μ] in
/-- **Unbiasedness of empirical integrals.** For identically distributed measurable samples
`X : ι → Ω → α` with common law `Q` and a `Q`-integrable strongly measurable observable `f : α → E`,
the expectation of `∫ y, f y ∂(sampleEmpiricalMeasure (fun i ↦ X i ω))` equals `∫ y, f y ∂Q`. -/
theorem expectation_integral_sampleEmpiricalMeasure [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Q : Measure α} {X : ι → Ω → α} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, μ.map (X i) = Q) {f : α → E} (hf : StronglyMeasurable f)
    (hint : Integrable f Q) :
    ∫ ω, (∫ y, f y ∂(sampleEmpiricalMeasure (fun i ↦ X i ω))) ∂μ = ∫ y, f y ∂Q := by
  simp_rw [integral_sampleEmpiricalMeasure _ hf]
  rw [integral_smul, integral_finsetSum]
  · have hterm : ∀ i : ι, ∫ ω, f (X i ω) ∂μ = ∫ y, f y ∂Q := by
      intro i
      rw [← hmap i, integral_map (hX i).aemeasurable hf.aestronglyMeasurable]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  · intro i _
    have hint_map : Integrable f (μ.map (X i)) := by rwa [hmap i]
    exact (integrable_map_measure hf.aestronglyMeasurable (hX i).aemeasurable).mp hint_map

/-- **Variance reduction for empirical integrals.** For pairwise independent, identically
distributed measurable samples `X : ι → Ω → α` with common law `Q` and a measurable real observable
`f ∈ L²(Q)`, the variance of the empirical integral `∫ y, f y ∂P̂_X` equals `Var[f; Q] / |ι|`. -/
theorem variance_integral_sampleEmpiricalMeasure {Q : Measure α}
    {X : ι → Ω → α} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {f : α → ℝ} (hf : Measurable f) (hfL2 : MemLp f 2 Q) :
    Var[fun ω ↦ ∫ y, f y ∂(sampleEmpiricalMeasure (fun i ↦ X i ω)); μ] =
      Var[f; Q] / (Fintype.card ι : ℝ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [sampleEmpiricalMeasure_of_isEmpty, integral_zero_measure, Fintype.card_eq_zero,
      Nat.cast_zero, div_zero]
    exact variance_zero μ
  simp_rw [integral_sampleEmpiricalMeasure _ hf.stronglyMeasurable, smul_eq_mul]
  rw [variance_const_mul]
  have hmem : ∀ i : ι, MemLp (fun ω ↦ f (X i ω)) 2 μ := by
    intro i
    have hL2 : MemLp f 2 (μ.map (X i)) := by rwa [hmap i]
    exact (memLp_map_measure_iff hf.aestronglyMeasurable (hX i).aemeasurable).mp hL2
  rw [variance_fun_sum hmem]
  have hsum : ∑ i : ι, ∑ j : ι, cov[fun ω ↦ f (X i ω), fun ω ↦ f (X j ω); μ] =
      (Fintype.card ι : ℝ) * Var[f; Q] := by
    calc
      ∑ i : ι, ∑ j : ι, cov[fun ω ↦ f (X i ω), fun ω ↦ f (X j ω); μ]
          = ∑ i : ι, cov[fun ω ↦ f (X i ω), fun ω ↦ f (X i ω); μ] := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · intro j _ hji
              exact ((hindep hji.symm).comp hf hf).covariance_eq_zero (hmem i) (hmem j)
            · intro hi
              exact (hi (Finset.mem_univ i)).elim
      _ = ∑ i : ι, Var[fun ω ↦ f (X i ω); μ] := by
            refine Finset.sum_congr rfl fun i _ ↦
              covariance_self (hf.comp (hX i)).aemeasurable
      _ = ∑ _i : ι, Var[f; Q] := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change Var[f ∘ X i; μ] = Var[f; Q]
            rw [← hmap i, variance_map hf.aemeasurable (hX i).aemeasurable]
      _ = (Fintype.card ι : ℝ) * Var[f; Q] := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

end Moments

-- Non-degenerate witness verifying `sampleEmpiricalMeasure` on a two-point real sample
-- `![0, 1] : Fin 2 → ℝ`: probability measure, exact half-line frequency `1/2`, and sample average
-- `1/2`.
example :
    ∃ x : Fin 2 → ℝ, x 0 ≠ x 1 ∧
      IsProbabilityMeasure (sampleEmpiricalMeasure x) ∧
      (sampleEmpiricalMeasure x).real (Set.Iic (1 / 2 : ℝ)) = 1 / 2 ∧
      (∫ y, y ∂(sampleEmpiricalMeasure x)) = 1 / 2 := by
  refine ⟨![0, 1], by norm_num, inferInstance, ?_, ?_⟩
  · rw [sampleEmpiricalMeasure_real_apply _ measurableSet_Iic, Fin.sum_univ_two]
    norm_num [Set.indicator_apply]
  · rw [integral_sampleEmpiricalMeasure_of_measurableSingletonClass _ (fun y : ℝ ↦ y),
      Fin.sum_univ_two]
    norm_num

end PaperLib.Statistics
