/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Semi-Continuous Measures and Lebesgue Decomposition Characterizations

This module develops the general theory of semi-continuous measures (which coincide with
non-singular measures when finite) with respect to a reference measure on an arbitrary measurable
space, connecting the null-set mass bound to Lebesgue decomposition, mutual singularity, product
measures, pushforwards along measurable equivalences, and concrete continuous and atomic witnesses.

Given measures `μ` and `ν` on a measurable space `α`, `μ` is semi-continuous with respect to `ν`
(`MeasureTheory.Measure.IsSemiContinuous μ ν`) if every measurable `ν`-null set `s` has strictly
smaller `μ`-mass than the whole space: `μ s < μ Set.univ`. For a probability measure `μ`, this
reduces to `μ s < 1` for every measurable `s` with `ν s = 0`. When `μ` is finite and admits a
Lebesgue decomposition `μ = ν.withDensity (μ.rnDeriv ν) + μ.singularPart ν` with respect to `ν`
(in particular whenever `ν` is σ-finite), semi-continuity of `μ` with respect to `ν` is equivalent
to non-singularity `¬ μ ⟂ₘ ν`, and equivalently to nonvanishing of the absolutely continuous
component `ν.withDensity (μ.rnDeriv ν) ≠ 0` (see Pollard, *A User's Guide to Measure Theoretic
Probability*, Cambridge University Press, 2002; Cohn, *Measure Theory*, 2nd ed., Birkhäuser, 2013,
§4.3).

## Main declarations

* `MeasureTheory.Measure.IsSemiContinuous`, `isSemiContinuous_def`, `isSemiContinuous_iff`,
  `IsSemiContinuous.measure_univ_pos`, `IsSemiContinuous.measure_ne_zero`,
  `isSemiContinuous_iff_lt_one`, `isSemiContinuous_iff_compl_pos`, `IsSemiContinuous.mono_ref`,
  `IsSemiContinuous.smul`, `IsSemiContinuous.add_left`, `IsSemiContinuous.add_right`,
  `IsSemiContinuous.of_absolutelyContinuous`, `isSemiContinuous_withDensity_iff`,
  `isSemiContinuous_withDensity`: core definition and permanence properties.
* `MeasureTheory.Measure.eq_withDensity_add_singularPart`,
  `MeasureTheory.Measure.lebesgueDecomposition_unique`,
  `MeasureTheory.Measure.IsSemiContinuous.not_mutuallySingular`,
  `MeasureTheory.Measure.IsSemiContinuous.iff_not_mutuallySingular`,
  `MeasureTheory.Measure.isSemiContinuous_iff_withDensity_ne_zero`,
  `MeasureTheory.Measure.isSemiContinuous_iff_withDensity_univ_pos`,
  `MeasureTheory.Measure.isSemiContinuous_iff_lintegral_rnDeriv_pos`,
  `MeasureTheory.Measure.isSemiContinuous_iff_singularPart_lt_univ`: Lebesgue decomposition
  uniqueness and non-singularity characterizations.
* `MeasureTheory.Measure.IsSemiContinuous.prod`,
  `MeasureTheory.Measure.IsSemiContinuous.map_of_ac`,
  `MeasureTheory.Measure.IsSemiContinuous.map_measurableEquiv_of_ac`,
  `MeasureTheory.Measure.IsSemiContinuous.of_map_measurableEquiv_of_ac`,
  `MeasureTheory.Measure.IsSemiContinuous.map_measurableEquiv`,
  `MeasureTheory.Measure.isSemiContinuous_map_measurableEquiv_iff`: product preservation and
  transfer across measurable equivalences.
* `MeasureTheory.Measure.isSemiContinuous_restrict_of_pos`,
  `MeasureTheory.Measure.isSemiContinuous_cond_of_pos`,
  `MeasureTheory.Measure.not_isSemiContinuous_dirac`,
  `MeasureTheory.Measure.isSemiContinuous_volume_restrict_Icc`,
  `MeasureTheory.Measure.isSemiContinuous_cond_volume_Icc`,
  `MeasureTheory.Measure.not_isSemiContinuous_dirac_volume`,
  `MeasureTheory.Measure.isSemiContinuous_dirac_add_volume_restrict_Icc`,
  `MeasureTheory.Measure.not_absolutelyContinuous_dirac_add_volume_restrict_Icc`,
  `MeasureTheory.Measure.not_mutuallySingular_count_dirac`,
  `MeasureTheory.Measure.not_isSemiContinuous_count_dirac`: concrete bridges and sharpness
  witnesses.

Following D. Pollard, *A User's Guide to Measure Theoretic Probability*
(Cambridge University Press, 2002) and D. L. Cohn, *Measure Theory*
(2nd ed., Birkhäuser, 2013, §4.3):

* `IsSemiContinuous`, `isSemiContinuous_def`,
  `isSemiContinuous_iff`.
* `IsSemiContinuous.lt_univ`,
  `IsSemiContinuous.measure_univ_pos`, `IsSemiContinuous.measure_ne_zero`,
  `IsSemiContinuous.neZero`, `not_isSemiContinuous_zero_left`, `not_isSemiContinuous_zero_right`,
  `isSemiContinuous_iff_lt_one`, `isSemiContinuous_iff_compl_pos`, `IsSemiContinuous.compl_pos`,
  `IsSemiContinuous.mono_ref`, `IsSemiContinuous.mono_ref_le`, `IsSemiContinuous.smul`,
  `isSemiContinuous_smul_iff`, `IsSemiContinuous.add_left`, `IsSemiContinuous.add_right`,
  `IsSemiContinuous.of_absolutelyContinuous`, `isSemiContinuous_self`,
  `isSemiContinuous_withDensity_iff`, `isSemiContinuous_withDensity`.
* `eq_withDensity_add_singularPart`,
  `lebesgueDecomposition_unique`, `IsSemiContinuous.not_mutuallySingular`,
  `IsSemiContinuous.iff_not_mutuallySingular`, `isSemiContinuous_iff_withDensity_ne_zero`,
  `isSemiContinuous_iff_withDensity_univ_pos`, `isSemiContinuous_iff_lintegral_rnDeriv_pos`,
  `isSemiContinuous_iff_singularPart_lt_univ`.
* `IsSemiContinuous.prod`, `IsSemiContinuous.map_of_ac`,
  `IsSemiContinuous.map_measurableEquiv_of_ac`, `IsSemiContinuous.of_map_measurableEquiv_of_ac`,
  `IsSemiContinuous.map_measurableEquiv`, `isSemiContinuous_map_measurableEquiv_iff`.
* `isSemiContinuous_restrict_of_pos`,
  `isSemiContinuous_cond_of_pos`, `not_isSemiContinuous_dirac`,
  `isSemiContinuous_volume_restrict_Icc`, `isSemiContinuous_cond_volume_Icc`,
  `not_isSemiContinuous_dirac_volume`, `isSemiContinuous_dirac_add_volume_restrict_Icc`,
  `not_absolutelyContinuous_dirac_add_volume_restrict_Icc`, `not_mutuallySingular_count_dirac`,
  `not_isSemiContinuous_count_dirac`.

## References

* Negin Musavi, Ziyao Guo, Geir E. Dullerud, Yingying Li, *Finite Sample Identification of
  Analytic Nonlinear Systems*, arXiv:2608.29908 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Filter
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory.Measure

/-! ### 1. Definition and Basic Permanence Properties -/

section Basic

variable {α : Type*} [MeasurableSpace α]

/-- A measure `μ` on a measurable space `α` is **semi-continuous** with respect to a reference
measure `ν` if every measurable `ν`-null set `s` has `μ`-measure strictly less than the total mass
`μ Set.univ`. For finite `μ`, this is equivalent to non-singularity `¬ μ ⟂ₘ ν`. -/
def IsSemiContinuous (μ ν : Measure α) : Prop :=
  ∀ s : Set α, MeasurableSet s → ν s = 0 → μ s < μ Set.univ

/-- Definitional unfolding of `MeasureTheory.Measure.IsSemiContinuous`. -/
theorem isSemiContinuous_def (μ ν : Measure α) :
    μ.IsSemiContinuous ν ↔ ∀ s : Set α, MeasurableSet s → ν s = 0 → μ s < μ Set.univ :=
  Iff.rfl

/-- Characterization of `MeasureTheory.Measure.IsSemiContinuous` on measurable `ν`-null sets. -/
theorem isSemiContinuous_iff {μ ν : Measure α} :
    μ.IsSemiContinuous ν ↔ ∀ s : Set α, MeasurableSet s → ν s = 0 → μ s < μ Set.univ :=
  Iff.rfl

/-- Applying `IsSemiContinuous` to a measurable `ν`-null set yields `μ s < μ Set.univ`. -/
theorem IsSemiContinuous.lt_univ {μ ν : Measure α} (h : μ.IsSemiContinuous ν) {s : Set α}
    (hs : MeasurableSet s) (hν : ν s = 0) :
    μ s < μ Set.univ :=
  h s hs hν

/-- If `μ` is semi-continuous with respect to `ν`, then `μ Set.univ` is strictly positive. -/
theorem IsSemiContinuous.measure_univ_pos {μ ν : Measure α} (h : μ.IsSemiContinuous ν) :
    0 < μ Set.univ := by
  simpa using h ∅ .empty measure_empty

/-- If `μ` is semi-continuous with respect to `ν`, then `μ` is nonzero. -/
theorem IsSemiContinuous.measure_ne_zero {μ ν : Measure α} (h : μ.IsSemiContinuous ν) :
    μ ≠ 0 :=
  Measure.measure_univ_pos.mp h.measure_univ_pos

/-- Bundled `NeZero μ` witness extracted from `μ.IsSemiContinuous ν`. -/
theorem IsSemiContinuous.neZero {μ ν : Measure α} (h : μ.IsSemiContinuous ν) :
    NeZero μ :=
  ⟨h.measure_ne_zero⟩

/-- The zero measure is never semi-continuous with respect to any reference measure. -/
theorem not_isSemiContinuous_zero_left (ν : Measure α) :
    ¬ (0 : Measure α).IsSemiContinuous ν :=
  fun h ↦ h.measure_ne_zero rfl

/-- No measure is semi-continuous with respect to the zero measure. -/
theorem not_isSemiContinuous_zero_right (μ : Measure α) :
    ¬ μ.IsSemiContinuous (0 : Measure α) :=
  fun h ↦ (lt_irrefl (μ Set.univ)) (h Set.univ .univ rfl)

/-- For a probability measure `μ`, semi-continuity with respect to `ν` is equivalent to every
measurable `ν`-null set having `μ`-measure strictly less than `1`. -/
theorem isSemiContinuous_iff_lt_one {μ ν : Measure α} [IsProbabilityMeasure μ] :
    μ.IsSemiContinuous ν ↔ ∀ s : Set α, MeasurableSet s → ν s = 0 → μ s < 1 := by
  simp [isSemiContinuous_iff]

/-- For a finite measure `μ`, semi-continuity with respect to `ν` is equivalent to every
measurable `ν`-null set having complement of strictly positive `μ`-measure. -/
theorem isSemiContinuous_iff_compl_pos {μ ν : Measure α} [IsFiniteMeasure μ] :
    μ.IsSemiContinuous ν ↔ ∀ s : Set α, MeasurableSet s → ν s = 0 → 0 < μ sᶜ := by
  rw [isSemiContinuous_iff]
  refine forall₃_congr fun s hs _ ↦ ?_
  rw [← measure_add_measure_compl hs (μ := μ)]
  exact ⟨fun h ↦ pos_iff_ne_zero.mpr fun hc ↦ (by simp [hc] at h),
    fun h ↦ ENNReal.lt_add_right (measure_ne_top μ s) h.ne'⟩

/-- If `μ` is semi-continuous with respect to `ν`, then the complement of any measurable `ν`-null
set has strictly positive `μ`-measure. -/
theorem IsSemiContinuous.compl_pos {μ ν : Measure α} (h : μ.IsSemiContinuous ν) {s : Set α}
    (hs : MeasurableSet s) (hν : ν s = 0) :
    0 < μ sᶜ := by
  by_contra! hc
  have hle : μ Set.univ ≤ μ s := by
    calc
      μ Set.univ = μ (s ∪ sᶜ) := by rw [union_compl_self]
      _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
      _ = μ s := by rw [nonpos_iff_eq_zero.mp hc, add_zero]
  exact (h.lt_univ hs hν).not_ge hle

/-- Monotonicity in the reference measure: if `μ` is semi-continuous with respect to `ν` and
`ν ≪ ν'`, then `μ` is semi-continuous with respect to `ν'`. -/
theorem IsSemiContinuous.mono_ref {μ ν ν' : Measure α} (h : μ.IsSemiContinuous ν)
    (hν : ν ≪ ν') :
    μ.IsSemiContinuous ν' :=
  fun s hs hν's ↦ h s hs (hν hν's)

/-- If `μ` is semi-continuous with respect to `ν` and `ν ≤ ν'`, then `μ` is semi-continuous with
respect to `ν'`. -/
theorem IsSemiContinuous.mono_ref_le {μ ν ν' : Measure α} (h : μ.IsSemiContinuous ν)
    (hle : ν ≤ ν') :
    μ.IsSemiContinuous ν' :=
  h.mono_ref (absolutelyContinuous_of_le hle)

/-- Scaling a semi-continuous measure by a finite nonzero scalar `c : ℝ≥0∞` preserves
semi-continuity. -/
theorem IsSemiContinuous.smul {μ ν : Measure α} (h : μ.IsSemiContinuous ν) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ∞) :
    (c • μ).IsSemiContinuous ν := by
  intro s hs hνs
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_mul_right hc₀ hc_top (h s hs hνs)

/-- For a finite nonzero scalar `c : ℝ≥0∞`, `(c • μ).IsSemiContinuous ν` is equivalent to
`μ.IsSemiContinuous ν`. -/
theorem isSemiContinuous_smul_iff {μ ν : Measure α} {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ∞) :
    (c • μ).IsSemiContinuous ν ↔ μ.IsSemiContinuous ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hc₀ hc_top⟩
  have hinv := h.smul (ENNReal.inv_ne_zero.mpr hc_top) (ENNReal.inv_ne_top.mpr hc₀)
  rwa [← smul_assoc, smul_eq_mul, ENNReal.inv_mul_cancel hc₀ hc_top, one_smul] at hinv

/-- Adding an arbitrary finite measure on the right preserves semi-continuity: if `μ` is
semi-continuous with respect to `ν` and `μ'` is finite, then `(μ + μ').IsSemiContinuous ν`. -/
theorem IsSemiContinuous.add_right {μ μ' ν : Measure α} (h : μ.IsSemiContinuous ν)
    [IsFiniteMeasure μ'] :
    (μ + μ').IsSemiContinuous ν := by
  intro s hs hνs
  simp only [add_apply]
  exact ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ' s) (h s hs hνs)
    (measure_mono (subset_univ s))

/-- Adding an arbitrary finite measure on the left preserves semi-continuity: if `μ` is
semi-continuous with respect to `ν` and `μ'` is finite, then `(μ' + μ).IsSemiContinuous ν`. -/
theorem IsSemiContinuous.add_left {μ μ' ν : Measure α} (h : μ.IsSemiContinuous ν)
    [IsFiniteMeasure μ'] :
    (μ' + μ).IsSemiContinuous ν := by
  rw [add_comm]
  exact h.add_right

/-- Any nonzero measure `μ` that is absolutely continuous with respect to `ν` is semi-continuous
with respect to `ν`. -/
theorem IsSemiContinuous.of_absolutelyContinuous {μ ν : Measure α} (hμ : μ ≠ 0) (hac : μ ≪ ν) :
    μ.IsSemiContinuous ν := by
  intro s _ hνs
  rw [hac hνs]
  exact Measure.measure_univ_pos.mpr hμ

/-- Any nonzero measure is semi-continuous with respect to itself. -/
theorem isSemiContinuous_self {μ : Measure α} (hμ : μ ≠ 0) :
    μ.IsSemiContinuous μ :=
  IsSemiContinuous.of_absolutelyContinuous hμ AbsolutelyContinuous.rfl

/-- `ν.withDensity f` is semi-continuous with respect to `ν` if and only if `0 < ∫⁻ x, f x ∂ν`. -/
theorem isSemiContinuous_withDensity_iff {ν : Measure α} {f : α → ℝ≥0∞} :
    (ν.withDensity f).IsSemiContinuous ν ↔ 0 < ∫⁻ x, f x ∂ν := by
  refine ⟨fun h ↦ ?_, fun hpos ↦ ?_⟩
  · simpa [withDensity_apply f .univ] using h.measure_univ_pos
  · refine IsSemiContinuous.of_absolutelyContinuous ?_ (withDensity_absolutelyContinuous ν f)
    rw [← Measure.measure_univ_pos]
    simpa [withDensity_apply f .univ] using hpos

/-- If `0 < ∫⁻ x, f x ∂ν`, then `ν.withDensity f` is semi-continuous with respect to `ν`. -/
theorem isSemiContinuous_withDensity {ν : Measure α} {f : α → ℝ≥0∞}
    (hpos : 0 < ∫⁻ x, f x ∂ν) :
    (ν.withDensity f).IsSemiContinuous ν :=
  isSemiContinuous_withDensity_iff.mpr hpos

end Basic

/-! ### 2. Lebesgue Decomposition Uniqueness and Non-Singularity Characterizations -/

section LebesgueDecomposition

variable {α : Type*} [MeasurableSpace α]

/-- Canonical Lebesgue decomposition written with the absolutely continuous part first:
`μ = ν.withDensity (μ.rnDeriv ν) + μ.singularPart ν`. -/
theorem eq_withDensity_add_singularPart (μ ν : Measure α) [μ.HaveLebesgueDecomposition ν] :
    μ = ν.withDensity (μ.rnDeriv ν) + μ.singularPart ν :=
  (rnDeriv_add_singularPart μ ν).symm

/-- **Uniqueness of the Lebesgue decomposition**: if `μ = μac + μs` where `μac ≪ ν`, `μs ⟂ₘ ν`,
and `μac` admits a Lebesgue decomposition with respect to `ν` (automatic when `μ` is s-finite and
`ν` is σ-finite), then `μac = ν.withDensity (μ.rnDeriv ν)` and `μs = μ.singularPart ν`. -/
theorem lebesgueDecomposition_unique {μ ν μac μs : Measure α} [μac.HaveLebesgueDecomposition ν]
    (h_eq : μ = μac + μs) (hac : μac ≪ ν) (hs : μs ⟂ₘ ν) :
    μac = ν.withDensity (μ.rnDeriv ν) ∧ μs = μ.singularPart ν := by
  have hμac_wd : ν.withDensity (μac.rnDeriv ν) = μac := withDensity_rnDeriv_eq μac ν hac
  have hdecomp : μ = μs + ν.withDensity (μac.rnDeriv ν) := by
    rw [hμac_wd, add_comm, ← h_eq]
  exact ⟨hμac_wd.symm.trans (eq_withDensity_rnDeriv (measurable_rnDeriv μac ν) hs hdecomp),
    eq_singularPart (measurable_rnDeriv μac ν) hs hdecomp⟩

/-- If `μ` is semi-continuous with respect to `ν`, then `μ` and `ν` are not mutually singular. -/
theorem IsSemiContinuous.not_mutuallySingular {μ ν : Measure α} (h : μ.IsSemiContinuous ν) :
    ¬ μ ⟂ₘ ν := by
  rintro ⟨s, hs, hμs, hνsc⟩
  have hlt : μ sᶜ < μ Set.univ := h sᶜ hs.compl hνsc
  have huniv : μ Set.univ = μ sᶜ := by
    rw [← measure_add_measure_compl hs, hμs, zero_add]
  exact hlt.ne huniv.symm

/-- **Characterization of semi-continuity via non-singularity**: a finite measure `μ` is
semi-continuous with respect to `ν` if and only if `μ` and `ν` are not mutually singular. -/
theorem IsSemiContinuous.iff_not_mutuallySingular {μ ν : Measure α} [IsFiniteMeasure μ] :
    μ.IsSemiContinuous ν ↔ ¬ μ ⟂ₘ ν := by
  refine ⟨IsSemiContinuous.not_mutuallySingular, fun hnot s hs hνs ↦ ?_⟩
  refine lt_of_le_of_ne (measure_mono (subset_univ s)) fun heq ↦ hnot ?_
  have hcompl : μ sᶜ = 0 := by
    have hadd : μ s + μ sᶜ = μ s + 0 := by
      rw [measure_add_measure_compl hs, heq, add_zero]
    exact ENNReal.add_right_inj (measure_ne_top μ s) |>.mp hadd
  exact ⟨sᶜ, hs.compl, hcompl, by simpa using hνs⟩

/-- For a finite measure `μ` having a Lebesgue decomposition with respect to `ν`, semi-continuity
is equivalent to `ν.withDensity (μ.rnDeriv ν) ≠ 0`. -/
theorem isSemiContinuous_iff_withDensity_ne_zero {μ ν : Measure α} [IsFiniteMeasure μ]
    [μ.HaveLebesgueDecomposition ν] :
    μ.IsSemiContinuous ν ↔ ν.withDensity (μ.rnDeriv ν) ≠ 0 := by
  rw [IsSemiContinuous.iff_not_mutuallySingular, Ne, withDensity_rnDeriv_eq_zero]

/-- For a finite measure `μ` having a Lebesgue decomposition with respect to `ν`, semi-continuity
is equivalent to strict positivity of the total mass of `ν.withDensity (μ.rnDeriv ν)`. -/
theorem isSemiContinuous_iff_withDensity_univ_pos {μ ν : Measure α} [IsFiniteMeasure μ]
    [μ.HaveLebesgueDecomposition ν] :
    μ.IsSemiContinuous ν ↔ 0 < ν.withDensity (μ.rnDeriv ν) Set.univ := by
  rw [isSemiContinuous_iff_withDensity_ne_zero, measure_univ_pos]

/-- For a finite measure `μ` having a Lebesgue decomposition with respect to `ν`, semi-continuity
is equivalent to `0 < ∫⁻ x, μ.rnDeriv ν x ∂ν`. -/
theorem isSemiContinuous_iff_lintegral_rnDeriv_pos {μ ν : Measure α} [IsFiniteMeasure μ]
    [μ.HaveLebesgueDecomposition ν] :
    μ.IsSemiContinuous ν ↔ 0 < ∫⁻ x, μ.rnDeriv ν x ∂ν := by
  rw [isSemiContinuous_iff_withDensity_univ_pos, withDensity_apply _ .univ, Measure.restrict_univ]

/-- For a finite measure `μ` having a Lebesgue decomposition with respect to `ν`, semi-continuity
is equivalent to `(μ.singularPart ν) Set.univ < μ Set.univ`. -/
theorem isSemiContinuous_iff_singularPart_lt_univ {μ ν : Measure α} [IsFiniteMeasure μ]
    [μ.HaveLebesgueDecomposition ν] :
    μ.IsSemiContinuous ν ↔ μ.singularPart ν Set.univ < μ Set.univ := by
  rw [isSemiContinuous_iff_withDensity_univ_pos]
  have hdecomp : μ Set.univ = μ.singularPart ν Set.univ +
      ν.withDensity (μ.rnDeriv ν) Set.univ := by
    conv_lhs => rw [haveLebesgueDecomposition_add μ ν, add_apply]
  have hfin : μ.singularPart ν Set.univ ≠ ∞ := measure_ne_top (μ.singularPart ν) Set.univ
  rw [hdecomp]
  exact ⟨fun hpos ↦ ENNReal.lt_add_right hfin hpos.ne',
    fun hlt ↦ pos_iff_ne_zero.mpr fun hz ↦ by simp [hz] at hlt⟩

end LebesgueDecomposition

/-! ### 3. Product Preservation and Measurable Equivalences -/

section ProdAndMap

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- **Product preservation of semi-continuity**: if `μ₁` and `μ₂` are finite measures that are
semi-continuous with respect to a reference measure `ν₁` and a σ-finite reference measure `ν₂`,
then the product measure `μ₁.prod μ₂` is semi-continuous with respect to `ν₁.prod ν₂`. -/
theorem IsSemiContinuous.prod {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [SigmaFinite ν₂]
    (h₁ : μ₁.IsSemiContinuous ν₁) (h₂ : μ₂.IsSemiContinuous ν₂) :
    (μ₁.prod μ₂).IsSemiContinuous (ν₁.prod ν₂) := by
  rw [IsSemiContinuous.iff_not_mutuallySingular]
  rintro ⟨s, hs, hμs, hνsc⟩
  have hν_ae : ∀ᵐ x ∂ν₁, ν₂ (Prod.mk x ⁻¹' sᶜ) = 0 :=
    (measure_prod_null hs.compl).mp hνsc
  have hμ_ae : ∀ᵐ x ∂μ₁, μ₂ (Prod.mk x ⁻¹' s) = 0 :=
    (measure_prod_null hs).mp hμs
  let E : Set α := {x | ν₂ (Prod.mk x ⁻¹' sᶜ) = 0}
  have hE_meas : MeasurableSet E :=
    (measurable_measure_prodMk_left hs.compl) (measurableSet_singleton 0)
  have hν₁_Ec : ν₁ Eᶜ = 0 := by
    rwa [ae_iff] at hν_ae
  have hμ₁_E_pos : 0 < μ₁ E := h₁.compl_pos hE_meas.compl hν₁_Ec |>.trans_eq (by simp)
  let F : Set α := {x | μ₂ (Prod.mk x ⁻¹' s) = 0}
  have hμ₁_Fc : μ₁ Fᶜ = 0 := by
    rwa [ae_iff] at hμ_ae
  have hEF_pos : 0 < μ₁ (E ∩ F) := by
    have hle : μ₁ E ≤ μ₁ (E ∩ F) + μ₁ Fᶜ := by
      calc
        μ₁ E ≤ μ₁ ((E ∩ F) ∪ Fᶜ) := measure_mono fun x hx ↦ by
          by_cases hxF : x ∈ F
          · exact Or.inl ⟨hx, hxF⟩
          · exact Or.inr hxF
        _ ≤ μ₁ (E ∩ F) + μ₁ Fᶜ := measure_union_le _ _
    rw [hμ₁_Fc, add_zero] at hle
    exact hμ₁_E_pos.trans_le hle
  obtain ⟨x, hxE, hxF⟩ := nonempty_of_measure_ne_zero hEF_pos.ne'
  have hx_s : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  have hμ₂_lt : μ₂ (Prod.mk x ⁻¹' s)ᶜ < μ₂ Set.univ := h₂ _ hx_s.compl hxE
  have hμ₂_eq : μ₂ Set.univ = μ₂ (Prod.mk x ⁻¹' s)ᶜ := by
    rw [← measure_add_measure_compl hx_s, hxF, zero_add]
  exact hμ₂_lt.ne hμ₂_eq.symm

/-- Pushforward of semi-continuity along a measurable map `f : α → γ`: if every measurable
`ν'`-null set pulls back to a `ν`-null set, then `(μ.map f).IsSemiContinuous ν'`. -/
theorem IsSemiContinuous.map_of_ac {μ ν : Measure α} {ν' : Measure γ} {f : α → γ}
    (hf : Measurable f) (hν : ∀ ⦃t : Set γ⦄, MeasurableSet t → ν' t = 0 → ν (f ⁻¹' t) = 0)
    (h : μ.IsSemiContinuous ν) :
    (μ.map f).IsSemiContinuous ν' := by
  intro t ht hν't
  rw [map_apply hf ht, map_apply hf .univ, preimage_univ]
  exact h (f ⁻¹' t) (hf ht) (hν ht hν't)

/-- Pushforward of semi-continuity along a measurable equivalence `e : α ≃ᵐ γ` under the absolute
continuity condition `ν ≪ ν'.map e.symm`. -/
theorem IsSemiContinuous.map_measurableEquiv_of_ac {μ ν : Measure α} {ν' : Measure γ}
    (e : α ≃ᵐ γ) (hν : ν ≪ ν'.map e.symm) (h : μ.IsSemiContinuous ν) :
    (μ.map e).IsSemiContinuous ν' := by
  refine IsSemiContinuous.map_of_ac e.measurable (fun t ht hν't ↦ hν ?_) h
  rw [map_apply e.symm.measurable (e.measurable ht)]
  have hpre : e.symm ⁻¹' (e ⁻¹' t) = t := by
    ext y
    simp
  rw [hpre]
  exact hν't

/-- Converse pullback along a measurable equivalence `e : α ≃ᵐ γ`: if
`(μ.map e).IsSemiContinuous ν'` and `ν' ≪ ν.map e`, then `μ.IsSemiContinuous ν`. -/
theorem IsSemiContinuous.of_map_measurableEquiv_of_ac {μ ν : Measure α} {ν' : Measure γ}
    (e : α ≃ᵐ γ) (hν : ν' ≪ ν.map e) (h : (μ.map e).IsSemiContinuous ν') :
    μ.IsSemiContinuous ν := by
  have hmap : ((μ.map e).map e.symm).IsSemiContinuous ν := by
    refine h.map_measurableEquiv_of_ac e.symm ?_
    simpa [MeasurableEquiv.symm_symm] using hν
  rwa [MeasurableEquiv.map_symm_map] at hmap

/-- Pushforward of semi-continuity along a measurable equivalence `e : α ≃ᵐ γ` that is
measure-preserving from `ν` to `ν'`. -/
theorem IsSemiContinuous.map_measurableEquiv {μ ν : Measure α} {ν' : Measure γ}
    (e : α ≃ᵐ γ) (he : MeasurePreserving e ν ν') (h : μ.IsSemiContinuous ν) :
    (μ.map e).IsSemiContinuous ν' := by
  refine h.map_measurableEquiv_of_ac e ?_
  rw [← he.map_eq, MeasurableEquiv.map_symm_map]

/-- If `e : α ≃ᵐ γ` is measure-preserving from `ν` to `ν'`, then `(μ.map e).IsSemiContinuous ν'`
is equivalent to `μ.IsSemiContinuous ν`. -/
theorem isSemiContinuous_map_measurableEquiv_iff {μ ν : Measure α} {ν' : Measure γ}
    (e : α ≃ᵐ γ) (he : MeasurePreserving e ν ν') :
    (μ.map e).IsSemiContinuous ν' ↔ μ.IsSemiContinuous ν :=
  ⟨fun h ↦ h.of_map_measurableEquiv_of_ac e he.map_eq.symm.absolutelyContinuous,
    fun h ↦ h.map_measurableEquiv e he⟩

end ProdAndMap

/-! ### 4. Concrete Bridges and Hypothesis-Sharpness Witnesses -/

section ConcreteWitnesses

variable {α : Type*} [MeasurableSpace α]

/-- Restricting a reference measure `ν` to any set `s` with `0 < ν s` produces a measure
semi-continuous with respect to `ν`. -/
theorem isSemiContinuous_restrict_of_pos {ν : Measure α} {s : Set α}
    (hpos : 0 < ν s) :
    (ν.restrict s).IsSemiContinuous ν := by
  refine IsSemiContinuous.of_absolutelyContinuous ?_ (absolutelyContinuous_of_le restrict_le_self)
  rw [← Measure.measure_univ_pos, restrict_apply_univ]
  exact hpos

/-- Conditioning a measure `ν` on a set `s` with `0 < ν s` and `ν s < ∞` produces a conditional
measure `ν[|s]` that is semi-continuous with respect to `ν`. -/
theorem isSemiContinuous_cond_of_pos {ν : Measure α} {s : Set α}
    (hpos : 0 < ν s) (hfin : ν s < ∞) :
    (ν[|s]).IsSemiContinuous ν := by
  refine IsSemiContinuous.of_absolutelyContinuous ?_ ProbabilityTheory.cond_absolutelyContinuous
  rw [Ne, ProbabilityTheory.cond_eq_zero, not_or]
  exact ⟨hfin.ne, hpos.ne'⟩

/-- On any measurable space with measurable singletons, the Dirac point mass `Measure.dirac x`
fails to be semi-continuous with respect to any atomless (`NullSingletonClass`) measure `ν`. -/
theorem not_isSemiContinuous_dirac [MeasurableSingletonClass α] (x : α) (ν : Measure α)
    [NullSingletonClass ν] :
    ¬ (Measure.dirac x).IsSemiContinuous ν := by
  intro h
  have hlt := h {x} (.singleton x) (measure_singleton x)
  simp at hlt

/-- **Positive 1D witness**: Lebesgue volume restricted to a nondegenerate closed interval
`Set.Icc a b` (`a < b`) on `ℝ` is semi-continuous with respect to `volume`. -/
theorem isSemiContinuous_volume_restrict_Icc {a b : ℝ} (hab : a < b) :
    (volume.restrict (Set.Icc a b)).IsSemiContinuous (volume : Measure ℝ) :=
  isSemiContinuous_restrict_of_pos (by simp [Real.volume_Icc, sub_pos.mpr hab])

/-- **Uniform probability 1D witness**: the uniform conditional probability measure
`volume[|Set.Icc a b]` on `[a, b] ⊆ ℝ` (`a < b`) is semi-continuous with respect to `volume`. -/
theorem isSemiContinuous_cond_volume_Icc {a b : ℝ} (hab : a < b) :
    ((volume : Measure ℝ)[|Set.Icc a b]).IsSemiContinuous (volume : Measure ℝ) :=
  isSemiContinuous_cond_of_pos (by simp [Real.volume_Icc, sub_pos.mpr hab])
    (by simp [Real.volume_Icc])

/-- **Negative 1D witness**: any Dirac measure `Measure.dirac x` on `ℝ` fails to be
semi-continuous with respect to Lebesgue `volume`. -/
theorem not_isSemiContinuous_dirac_volume (x : ℝ) :
    ¬ (Measure.dirac x).IsSemiContinuous (volume : Measure ℝ) :=
  not_isSemiContinuous_dirac x volume

/-- **Mixed atomic-plus-continuous 1D witness**: for any `x : ℝ` and `a < b`, the mixed finite
measure `Measure.dirac x + volume.restrict (Set.Icc a b)` is semi-continuous with respect to
Lebesgue `volume`. -/
theorem isSemiContinuous_dirac_add_volume_restrict_Icc (x : ℝ) {a b : ℝ} (hab : a < b) :
    (Measure.dirac x + volume.restrict (Set.Icc a b)).IsSemiContinuous (volume : Measure ℝ) :=
  (isSemiContinuous_volume_restrict_Icc hab).add_left

/-- **Strict separation from absolute continuity**: for any `x a b : ℝ`, the mixed measure
`Measure.dirac x + volume.restrict (Set.Icc a b)` is *not* absolutely continuous with respect to
`volume`, demonstrating (together with `isSemiContinuous_dirac_add_volume_restrict_Icc`) that
semi-continuity is strictly weaker than absolute continuity. -/
theorem not_absolutelyContinuous_dirac_add_volume_restrict_Icc (x : ℝ) (a b : ℝ) :
    ¬ (Measure.dirac x + volume.restrict (Set.Icc a b)) ≪ (volume : Measure ℝ) := by
  intro hac
  have hzero := hac (measure_singleton x : (volume : Measure ℝ) {x} = 0)
  simp at hzero

/-- **Finiteness-sharpness witness (part 1)**: on `ℕ`, counting measure `Measure.count` and
`Measure.dirac 0` are *not* mutually singular. -/
theorem not_mutuallySingular_count_dirac :
    ¬ (Measure.count : Measure ℕ) ⟂ₘ Measure.dirac 0 := by
  rintro ⟨s, _, hcs, hds⟩
  have h0s : 0 ∈ s := by
    by_contra h0
    have hmem : (0 : ℕ) ∈ sᶜ := h0
    have : Measure.dirac 0 sᶜ = 1 := dirac_apply_of_mem hmem
    rw [hds] at this
    exact zero_ne_one this
  have hle : (1 : ℝ≥0∞) ≤ Measure.count s := by
    calc
      (1 : ℝ≥0∞) = Measure.count ({0} : Set ℕ) := by simp
      _ ≤ Measure.count s := measure_mono (singleton_subset_iff.mpr h0s)
  rw [hcs] at hle
  exact zero_lt_one.not_ge hle

/-- **Finiteness-sharpness witness (part 2)**: on `ℕ`, counting measure `Measure.count` is *not*
semi-continuous with respect to `Measure.dirac 0`, proving that `[IsFiniteMeasure μ]` cannot be
dropped in `IsSemiContinuous.iff_not_mutuallySingular`. -/
theorem not_isSemiContinuous_count_dirac :
    ¬ (Measure.count : Measure ℕ).IsSemiContinuous (Measure.dirac 0) := by
  intro h
  have hnull : Measure.dirac 0 ({0}ᶜ : Set ℕ) = 0 := by simp
  have hlt := h ({0}ᶜ : Set ℕ) (MeasurableSet.singleton 0).compl hnull
  have hinf : ({0}ᶜ : Set ℕ).Infinite := (finite_singleton 0).infinite_compl
  rw [Measure.count_apply_infinite hinf] at hlt
  exact not_top_lt hlt

end ConcreteWitnesses

end MeasureTheory.Measure
