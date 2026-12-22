module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Richter–Rogosinski Moment Matching and Winkler's Extremal Support Theorem

This module formalizes finite Dirac mixtures (`ProbabilityTheory.finiteDiracMeasure`), moment
inequality and equality constraint sets (`ProbabilityTheory.momentInequalitySet`,
`ProbabilityTheory.momentEqualitySet`), the exact convex-hull expectation theorem on arbitrary
probability spaces (`ProbabilityTheory.mem_convexHull_image_integral`), the Richter–Rogosinski
finite-support moment-matching theorem (`ProbabilityTheory.exists_finite_dirac_integral_eq`,
`ProbabilityTheory.exists_finite_dirac_integral_pi_eq`), the simplex kernel pivot for
moment-constrained linear optimization (`ProbabilityTheory.exists_finite_dirac_integral_eq_and_le`,
`ProbabilityTheory.sInf_momentInequalitySet_eq_sInf_encard_support_le`), Winkler's extremal support
cardinality theorem (`ProbabilityTheory.encard_support_le_of_extreme_momentEqualitySet`,
`ProbabilityTheory.encard_support_le_of_extreme_momentInequalitySet`), and standard Lean axioms
sharpness and
Gaussian discretization witnesses.

## Main declarations

- Finite Dirac mixtures & moment constraint sets: `ProbabilityTheory.finiteDiracMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_finiteDiracMeasure`,
  `ProbabilityTheory.finiteDiracMeasure_compl_eq_zero`,
  `ProbabilityTheory.integrable_finiteDiracMeasure`,
  `ProbabilityTheory.integral_finiteDiracMeasure`,
  `ProbabilityTheory.support_finiteDiracMeasure_subset`,
  `ProbabilityTheory.encard_support_finiteDiracMeasure_le`,
  `ProbabilityTheory.momentInequalitySet`, `ProbabilityTheory.momentEqualitySet`,
  `ProbabilityTheory.smul_add_smul_mem_momentInequalitySet`,
  `ProbabilityTheory.smul_add_smul_mem_momentEqualitySet`.
- Convex-hull expectation & Richter–Rogosinski theorems:
  `ProbabilityTheory.mem_convexHull_image_integral`,
  `ProbabilityTheory.exists_finite_dirac_integral_eq`,
  `ProbabilityTheory.exists_finite_dirac_integral_pi_eq`,
  `ProbabilityTheory.exists_finite_dirac_support_integral_pi_eq`.
- Simplex kernel pivot & linear moment optimization:
  `ProbabilityTheory.exists_finite_dirac_integral_eq_and_le`,
  `ProbabilityTheory.nonempty_encard_support_le_iff_momentInequalitySet`,
  `ProbabilityTheory.nonempty_encard_support_le_iff_momentEqualitySet`,
  `ProbabilityTheory.sInf_momentInequalitySet_eq_sInf_encard_support_le`,
  `ProbabilityTheory.isLeast_encard_support_le_of_isLeast_momentInequalitySet`.
- Winkler's extreme point theorem:
  `ProbabilityTheory.encard_support_le_of_extreme_momentEqualitySet`,
  `ProbabilityTheory.encard_support_le_of_extreme_momentInequalitySet`.
- Sharpness & continuous-to-discrete witnesses:
  `ProbabilityTheory.eq_two_point_of_mem_momentEqualitySet_pair`,
  `ProbabilityTheory.two_point_mem_and_extreme_momentEqualitySet`,
  `ProbabilityTheory.eq_empty_momentEqualitySet_pair_encard_support_le_one`,
  `ProbabilityTheory.gaussianReal_mem_momentInequalitySet_and_support_univ`,
  `ProbabilityTheory.nonempty_momentInequalitySet_gaussian_encard_support_le_three`.

## References

* Adeel Mahmood, Aaron B. Wagner, *Channel Coding for Gaussian Channels with Multifaceted Power
  Constraints*, arXiv:2511.14849 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Finite Dirac mixtures and moment constraint sets -/

section FiniteDiracMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite weighted mixture of Dirac measures
`∑ r : Fin k, ENNReal.ofReal (w r) • Measure.dirac (ω r)` on a measurable space `Ω`. -/
def finiteDiracMeasure {k : ℕ} (w : Fin k → ℝ) (ω : Fin k → Ω) : Measure Ω :=
  ∑ r : Fin k, ENNReal.ofReal (w r) • Measure.dirac (ω r)

theorem finiteDiracMeasure_def {k : ℕ} (w : Fin k → ℝ) (ω : Fin k → Ω) :
    finiteDiracMeasure w ω = ∑ r : Fin k, ENNReal.ofReal (w r) • Measure.dirac (ω r) := rfl

/-- The empty `0`-atom Dirac mixture is the zero measure. -/
@[simp]
theorem finiteDiracMeasure_zero (w : Fin 0 → ℝ) (ω : Fin 0 → Ω) :
    finiteDiracMeasure w ω = 0 := by simp [finiteDiracMeasure]

/-- A finite Dirac mixture with zero weights is the zero measure. -/
@[simp]
theorem finiteDiracMeasure_zero_weights {k : ℕ} (ω : Fin k → Ω) :
    finiteDiracMeasure (0 : Fin k → ℝ) ω = 0 := by simp [finiteDiracMeasure]

/-- Evaluation of `finiteDiracMeasure w ω` on a measurable set `s`. -/
@[simp]
theorem finiteDiracMeasure_apply {k : ℕ} (w : Fin k → ℝ) (ω : Fin k → Ω) {s : Set Ω}
    (hs : MeasurableSet s) :
    finiteDiracMeasure w ω s = ∑ r : Fin k, ENNReal.ofReal (w r) * s.indicator 1 (ω r) := by
  simp [finiteDiracMeasure, hs]

/-- Every finite Dirac mixture is a finite measure. -/
instance instIsFiniteMeasureFiniteDiracMeasure {k : ℕ} (w : Fin k → ℝ) (ω : Fin k → Ω) :
    IsFiniteMeasure (finiteDiracMeasure w ω) where
  measure_univ_lt_top := by
    rw [finiteDiracMeasure_apply w ω MeasurableSet.univ]
    exact ENNReal.sum_lt_top.mpr fun r _ ↦ by simp

/-- A finite Dirac mixture with nonnegative weights summing to `1` is a probability measure. -/
@[simp]
theorem isProbabilityMeasure_finiteDiracMeasure {k : ℕ} {w : Fin k → ℝ} (hw : ∀ r, 0 ≤ w r)
    (hsum : ∑ r, w r = 1) (ω : Fin k → Ω) :
    IsProbabilityMeasure (finiteDiracMeasure w ω) where
  measure_univ := by
    rw [finiteDiracMeasure_apply w ω MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hw r, hsum, ENNReal.ofReal_one]

/-- When `s` is measurable and every atom `ω r` belongs to `s`,
`(finiteDiracMeasure w ω) sᶜ = 0`. -/
theorem finiteDiracMeasure_compl_eq_zero_of_measurableSet {k : ℕ} (w : Fin k → ℝ) {ω : Fin k → Ω}
    {s : Set Ω} (hs : MeasurableSet s) (hω : ∀ r, ω r ∈ s) :
    (finiteDiracMeasure w ω) sᶜ = 0 := by
  rw [finiteDiracMeasure_apply w ω hs.compl]
  exact Finset.sum_eq_zero fun r _ ↦ by simp [hω r]

/-- On a space with measurable singletons, if every atom `ω r` belongs to `s`, then
`(finiteDiracMeasure w ω) sᶜ = 0`. -/
@[simp]
theorem finiteDiracMeasure_compl_eq_zero [MeasurableSingletonClass Ω] {k : ℕ} (w : Fin k → ℝ)
    {ω : Fin k → Ω} {s : Set Ω} (hω : ∀ r, ω r ∈ s) :
    (finiteDiracMeasure w ω) sᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (range_subset_iff.mpr hω))
    (finiteDiracMeasure_compl_eq_zero_of_measurableSet w (finite_range ω).measurableSet
      mem_range_self)

/-- Every strongly measurable function into a normed group is integrable under any finite Dirac
mixture. -/
theorem integrable_finiteDiracMeasure_of_stronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (w : Fin k → ℝ) (ω : Fin k → Ω) {f : Ω → E} (hf : StronglyMeasurable f) :
    Integrable f (finiteDiracMeasure w ω) := by
  rw [finiteDiracMeasure]
  exact integrable_finsetSum_measure.mpr fun r _ ↦
    (integrable_dirac' hf eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Bochner integral of a strongly measurable function against a nonnegative finite Dirac
mixture. -/
theorem integral_finiteDiracMeasure_of_stronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ} {w : Fin k → ℝ} (hw : ∀ r, 0 ≤ w r)
    (ω : Fin k → Ω) {f : Ω → E} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂(finiteDiracMeasure w ω) = ∑ r : Fin k, w r • f (ω r) := by
  rw [finiteDiracMeasure, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_smul_measure, integral_dirac' f (ω r) hf, ENNReal.toReal_ofReal (hw r)]
  · exact fun r _ ↦ (integrable_dirac' hf eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- On a space with measurable singletons, every function into a normed group is integrable under
`finiteDiracMeasure w ω`. -/
@[simp]
theorem integrable_finiteDiracMeasure [MeasurableSingletonClass Ω] {E : Type*}
    [NormedAddCommGroup E] {k : ℕ} (w : Fin k → ℝ) (ω : Fin k → Ω) (f : Ω → E) :
    Integrable f (finiteDiracMeasure w ω) := by
  rw [finiteDiracMeasure]
  exact integrable_finsetSum_measure.mpr fun r _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- On a space with measurable singletons, the Bochner integral against a nonnegative finite Dirac
mixture is the finite weighted sum of point evaluations. -/
@[simp]
theorem integral_finiteDiracMeasure [MeasurableSingletonClass Ω] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ r, 0 ≤ w r) (ω : Fin k → Ω) (f : Ω → E) :
    ∫ x, f x ∂(finiteDiracMeasure w ω) = ∑ r : Fin k, w r • f (ω r) := by
  rw [finiteDiracMeasure, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw r)]
  · exact fun r _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

end FiniteDiracMeasure

section SupportFiniteDirac

variable {Ω : Type*} [TopologicalSpace Ω] [T1Space Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- On a `T₁` space with measurable open sets, the topological support of `finiteDiracMeasure w ω`
is contained in `Set.range ω`. -/
theorem support_finiteDiracMeasure_subset {k : ℕ} (w : Fin k → ℝ) (ω : Fin k → Ω) :
    (finiteDiracMeasure w ω).support ⊆ Set.range ω := by
  refine Measure.support_subset_of_isClosed (finite_range ω).isClosed ?_
  rw [mem_ae_iff]
  exact finiteDiracMeasure_compl_eq_zero w mem_range_self

/-- When all weights are strictly positive, the support of `finiteDiracMeasure w ω` equals
`Set.range ω`. -/
@[simp]
theorem support_finiteDiracMeasure_of_pos {k : ℕ} {w : Fin k → ℝ} (hw : ∀ r, 0 < w r)
    (ω : Fin k → Ω) :
    (finiteDiracMeasure w ω).support = Set.range ω := by
  refine Subset.antisymm (support_finiteDiracMeasure_subset w ω) ?_
  rintro _ ⟨r, rfl⟩
  rw [Measure.support_eq_forall_isOpen]
  intro u hωu hu
  rw [finiteDiracMeasure_apply w ω hu.measurableSet]
  refine lt_of_lt_of_le (b := ENNReal.ofReal (w r) * u.indicator 1 (ω r)) ?_
    (Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (w i) * u.indicator 1 (ω i))
      (fun _ _ ↦ zero_le) (Finset.mem_univ r))
  simp [hωu, hw r]

/-- On a `T₁` space with measurable open sets, the extended cardinality of the support of
`finiteDiracMeasure w ω` is at most `k`. -/
theorem encard_support_finiteDiracMeasure_le {k : ℕ} (w : Fin k → ℝ) (ω : Fin k → Ω) :
    (finiteDiracMeasure w ω).support.encard ≤ k := by
  calc
    (finiteDiracMeasure w ω).support.encard ≤ (Set.range ω).encard :=
      encard_le_encard (support_finiteDiracMeasure_subset w ω)
    _ = (ω '' univ).encard := by rw [image_univ]
    _ ≤ (univ : Set (Fin k)).encard := encard_image_le ω univ
    _ = k := by simp

end SupportFiniteDirac

section MomentSets

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- The set of probability measures concentrated on `s` whose `m` generalized moments under `g` are
integrable and bounded above by `c`. -/
def momentInequalitySet (s : Set Ω) (g : Fin m → Ω → ℝ) (c : Fin m → ℝ) : Set (Measure Ω) :=
  {μ | IsProbabilityMeasure μ ∧ μ sᶜ = 0 ∧ ∀ j : Fin m, Integrable (g j) μ ∧ ∫ x, g j x ∂μ ≤ c j}

theorem momentInequalitySet_def (s : Set Ω) (g : Fin m → Ω → ℝ) (c : Fin m → ℝ) :
    momentInequalitySet s g c =
      {μ | IsProbabilityMeasure μ ∧ μ sᶜ = 0 ∧
        ∀ j : Fin m, Integrable (g j) μ ∧ ∫ x, g j x ∂μ ≤ c j} := rfl

/-- The set of probability measures concentrated on `s` whose `m` generalized moments under `g` are
integrable and equal to `c`. -/
def momentEqualitySet (s : Set Ω) (g : Fin m → Ω → ℝ) (c : Fin m → ℝ) : Set (Measure Ω) :=
  {μ | IsProbabilityMeasure μ ∧ μ sᶜ = 0 ∧ ∀ j : Fin m, Integrable (g j) μ ∧ ∫ x, g j x ∂μ = c j}

theorem momentEqualitySet_def (s : Set Ω) (g : Fin m → Ω → ℝ) (c : Fin m → ℝ) :
    momentEqualitySet s g c =
      {μ | IsProbabilityMeasure μ ∧ μ sᶜ = 0 ∧
        ∀ j : Fin m, Integrable (g j) μ ∧ ∫ x, g j x ∂μ = c j} := rfl

@[simp, grind =]
theorem mem_momentInequalitySet_iff {s : Set Ω} {g : Fin m → Ω → ℝ} {c : Fin m → ℝ}
    {μ : Measure Ω} :
    μ ∈ momentInequalitySet s g c ↔
      IsProbabilityMeasure μ ∧ μ sᶜ = 0 ∧
        ∀ j : Fin m, Integrable (g j) μ ∧ ∫ x, g j x ∂μ ≤ c j := Iff.rfl

@[simp, grind =]
theorem mem_momentEqualitySet_iff {s : Set Ω} {g : Fin m → Ω → ℝ} {c : Fin m → ℝ}
    {μ : Measure Ω} :
    μ ∈ momentEqualitySet s g c ↔
      IsProbabilityMeasure μ ∧ μ sᶜ = 0 ∧
        ∀ j : Fin m, Integrable (g j) μ ∧ ∫ x, g j x ∂μ = c j := Iff.rfl

/-- Every measure satisfying moment equalities also satisfies the corresponding moment
inequalities. -/
theorem momentEqualitySet_subset_momentInequalitySet {s : Set Ω} {g : Fin m → Ω → ℝ}
    {c : Fin m → ℝ} :
    momentEqualitySet s g c ⊆ momentInequalitySet s g c :=
  fun _ ⟨hprob, hs, hg⟩ ↦ ⟨hprob, hs, fun j ↦ ⟨(hg j).1, (hg j).2.le⟩⟩

/-- Convexity of `momentInequalitySet` under affine combinations of probability measures. -/
theorem smul_add_smul_mem_momentInequalitySet {s : Set Ω} {g : Fin m → Ω → ℝ} {c : Fin m → ℝ}
    {μ₁ μ₂ : Measure Ω} (hμ₁ : μ₁ ∈ momentInequalitySet s g c)
    (hμ₂ : μ₂ ∈ momentInequalitySet s g c) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂ ∈ momentInequalitySet s g c := by
  obtain ⟨hprob₁, hs₁, hg₁⟩ := hμ₁
  obtain ⟨hprob₂, hs₂, hg₂⟩ := hμ₂
  refine ⟨⟨?_⟩, by simp [hs₁, hs₂], fun j ↦ ?_⟩
  · simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  · have hint₁ : Integrable (g j) (ENNReal.ofReal a • μ₁) :=
      (hg₁ j).1.smul_measure ENNReal.ofReal_ne_top
    have hint₂ : Integrable (g j) (ENNReal.ofReal b • μ₂) :=
      (hg₂ j).1.smul_measure ENNReal.ofReal_ne_top
    refine ⟨hint₁.add_measure hint₂, ?_⟩
    rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    simp only [smul_eq_mul]
    calc
      a * ∫ x, g j x ∂μ₁ + b * ∫ x, g j x ∂μ₂ ≤ a * c j + b * c j := by
        gcongr; exacts [(hg₁ j).2, (hg₂ j).2]
      _ = (a + b) * c j := by ring
      _ = c j := by rw [hab, one_mul]

/-- Convexity of `momentEqualitySet` under affine combinations of probability measures. -/
theorem smul_add_smul_mem_momentEqualitySet {s : Set Ω} {g : Fin m → Ω → ℝ} {c : Fin m → ℝ}
    {μ₁ μ₂ : Measure Ω} (hμ₁ : μ₁ ∈ momentEqualitySet s g c)
    (hμ₂ : μ₂ ∈ momentEqualitySet s g c) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂ ∈ momentEqualitySet s g c := by
  obtain ⟨hprob₁, hs₁, hg₁⟩ := hμ₁
  obtain ⟨hprob₂, hs₂, hg₂⟩ := hμ₂
  refine ⟨⟨?_⟩, by simp [hs₁, hs₂], fun j ↦ ?_⟩
  · simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  · have hint₁ : Integrable (g j) (ENNReal.ofReal a • μ₁) :=
      (hg₁ j).1.smul_measure ENNReal.ofReal_ne_top
    have hint₂ : Integrable (g j) (ENNReal.ofReal b • μ₂) :=
      (hg₂ j).1.smul_measure ENNReal.ofReal_ne_top
    refine ⟨hint₁.add_measure hint₂, ?_⟩
    rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    simp only [smul_eq_mul, (hg₁ j).2, (hg₂ j).2]
    calc
      a * c j + b * c j = (a + b) * c j := by ring
      _ = c j := by rw [hab, one_mul]

end MomentSets

/-! ### Bochner expectation in exact convex hulls and Richter–Rogosinski theorem -/

section RichterRogosinski

private lemma zero_mem_convexHull_of_mem_submodule.{u} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s t : Set Ω} (ht : μ tᶜ = 0) (hts : t ⊆ s)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ψ₀ : Ω → E} (hΨ₀ : Integrable Ψ₀ μ) (hΨ₀_int : ∫ x, Ψ₀ x ∂μ = 0)
    (W : Submodule ℝ E) (hW_ne : W ≠ ⊤) (htW : ∀ x ∈ t, Ψ₀ x ∈ W)
    (ih : ∀ m < Module.finrank ℝ E,
      ∀ {t' : Set Ω}, μ t'ᶜ = 0 →
      ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
      Module.finrank ℝ F = m → ∀ {Φ : Ω → F}, Integrable Φ μ →
      ∫ x, Φ x ∂μ ∈ convexHull ℝ (Φ '' t')) :
    (0 : E) ∈ convexHull ℝ (Ψ₀ '' s) := by
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  let P : E →L[ℝ] W := (W.projectionOnto W' hWW').toContinuousLinearMap
  let Φ : Ω → W := fun x ↦ P (Ψ₀ x)
  have hΦ : Integrable Φ μ := P.integrable_comp hΨ₀
  have hΦ_int : ∫ x, Φ x ∂μ = 0 := by
    rw [show Φ = fun x ↦ P (Ψ₀ x) from rfl, P.integral_comp_comm hΨ₀, hΨ₀_int, map_zero]
  have hdim : Module.finrank ℝ W < Module.finrank ℝ E := Submodule.finrank_lt hW_ne
  have h0W : (0 : W) ∈ convexHull ℝ (Φ '' t) := by
    rw [← hΦ_int]
    exact ih (Module.finrank ℝ W) hdim ht W rfl hΦ
  have h0_img : (0 : E) ∈ W.subtype '' convexHull ℝ (Φ '' t) := ⟨0, h0W, map_zero _⟩
  rw [W.subtype.image_convexHull] at h0_img
  refine convexHull_mono ?_ h0_img
  rintro _ ⟨_, ⟨x, hxt, rfl⟩, rfl⟩
  have hproj : W.subtype (P (Ψ₀ x)) = Ψ₀ x := by
    simpa [P] using
      congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hWW' (htW x hxt))
  rw [hproj]
  exact ⟨x, hts hxt, rfl⟩

private lemma mem_convexHull_image_integral_aux.{u} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) :
    ∀ {s : Set Ω}, μ sᶜ = 0 →
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    Module.finrank ℝ E = d → ∀ {Ψ : Ω → E}, Integrable Ψ μ →
    ∫ x, Ψ x ∂μ ∈ convexHull ℝ (Ψ '' s) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s hs E _ _ _ hd Ψ hΨ
    let avg : E := ∫ x, Ψ x ∂μ
    let Ψ₀ : Ω → E := fun x ↦ Ψ x - avg
    have hΨ₀ : Integrable Ψ₀ μ := hΨ.sub (integrable_const avg)
    have hΨ₀_int : ∫ x, Ψ₀ x ∂μ = 0 := by
      change ∫ x, (Ψ x - avg) ∂μ = 0
      rw [integral_sub hΨ (integrable_const avg), integral_const]
      simp [avg]
    let K₀ : Set E := convexHull ℝ (Ψ₀ '' s)
    suffices h0_mem : (0 : E) ∈ K₀ by
      let T : E →ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ avg
      have himg : T '' K₀ = convexHull ℝ (Ψ '' s) := by
        rw [AffineMap.image_convexHull, ← image_comp]
        refine congrArg (convexHull ℝ) (image_congr fun x _ ↦ ?_)
        simp [T, Ψ₀]
      have hT0 : T 0 = avg := by simp [T]
      rw [← himg]
      exact ⟨0, h0_mem, hT0⟩
    have hs_ae : ∀ᵐ x ∂μ, x ∈ s := mem_ae_iff.mpr hs
    have h0_clos : (0 : E) ∈ closure K₀ := by
      rw [← hΨ₀_int]
      refine (convex_convexHull ℝ (Ψ₀ '' s)).closure.integral_mem isClosed_closure ?_ hΨ₀
      filter_upwards [hs_ae] with x hxs
      exact subset_closure (subset_convexHull ℝ (Ψ₀ '' s) ⟨x, hxs, rfl⟩)
    by_contra h0_not
    have ih' : ∀ m < Module.finrank ℝ E,
        ∀ {t' : Set Ω}, μ t'ᶜ = 0 →
        ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
        Module.finrank ℝ F = m → ∀ {Φ : Ω → F}, Integrable Φ μ →
        ∫ x, Φ x ∂μ ∈ convexHull ℝ (Φ '' t') := fun m hm t' ht' F _ _ _ hF Φ hΦ ↦
      ih m (hd ▸ hm) ht' F hF hΦ
    by_cases hint : (interior K₀).Nonempty
    · have h0_int : (0 : E) ∉ interior K₀ := fun h ↦ h0_not (interior_subset h)
      obtain ⟨f, hf_ne, hf_le⟩ :=
        geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ _) h0_int hint
      let L : E →L[ℝ] ℝ := -f
      have hL_nonneg : ∀ y ∈ K₀, 0 ≤ L y := fun y hy ↦ by
        have hfy := hf_le y hy
        simp only [map_zero] at hfy
        simp [L, hfy]
      let W : Submodule ℝ E := LinearMap.ker (L : E →ₗ[ℝ] ℝ)
      have hW_ne : W ≠ ⊤ := fun hW ↦ hf_ne <| by
        ext v
        have hv : v ∈ W := by rw [hW]; trivial
        have hLv : L v = 0 := LinearMap.mem_ker.mp hv
        simpa [L] using hLv
      have hg_int : Integrable (fun x ↦ L (Ψ₀ x)) μ := L.integrable_comp hΨ₀
      have hg_zero : ∫ x, L (Ψ₀ x) ∂μ = 0 := by
        rw [L.integral_comp_comm hΨ₀, hΨ₀_int, map_zero]
      have hg_ae_nonneg : 0 ≤ᵐ[μ] fun x ↦ L (Ψ₀ x) := by
        filter_upwards [hs_ae] with x hxs
        exact hL_nonneg (Ψ₀ x) (subset_convexHull ℝ (Ψ₀ '' s) ⟨x, hxs, rfl⟩)
      have hg_ae_zero : (fun x ↦ L (Ψ₀ x)) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hg_ae_nonneg hg_int).mp hg_zero
      let s' : Set Ω := {x ∈ s | Ψ₀ x ∈ W}
      have hs' : μ s'ᶜ = 0 := by
        rw [← mem_ae_iff]
        filter_upwards [hs_ae, hg_ae_zero] with x hxs hx0
        exact ⟨hxs, LinearMap.mem_ker.mpr hx0⟩
      exact h0_not (zero_mem_convexHull_of_mem_submodule hs' (fun _ hx ↦ hx.1) hΨ₀ hΨ₀_int W hW_ne
        (fun _ hx ↦ hx.2) ih')
    · have haff_ne : affineSpan ℝ K₀ ≠ ⊤ :=
        mt ((convex_convexHull ℝ (Ψ₀ '' s)).interior_nonempty_iff_affineSpan_eq_top.mpr) hint
      have h0_aff : (0 : E) ∈ affineSpan ℝ K₀ :=
        closure_minimal (subset_affineSpan ℝ K₀)
          (affineSpan ℝ K₀).isClosed_of_finiteDimensional h0_clos
      let W : Submodule ℝ E := (affineSpan ℝ K₀).direction
      have hW_ne : W ≠ ⊤ := fun hW ↦ haff_ne <| by
        ext v
        simp only [AffineSubspace.mem_top, iff_true]
        have hvW : v ∈ W := hW ▸ Submodule.mem_top
        simpa using AffineSubspace.vadd_mem_of_mem_direction hvW h0_aff
      have hsW : ∀ x ∈ s, Ψ₀ x ∈ W := fun x hxs ↦ by
        have hx_aff : Ψ₀ x ∈ affineSpan ℝ K₀ :=
          subset_affineSpan ℝ K₀ (subset_convexHull ℝ (Ψ₀ '' s) ⟨x, hxs, rfl⟩)
        simpa using AffineSubspace.vsub_mem_direction hx_aff h0_aff
      exact h0_not (zero_mem_convexHull_of_mem_submodule hs Subset.rfl hΨ₀ hΨ₀_int W hW_ne hsW ih')

/-- On any probability space `(Ω, μ)` with `μ sᶜ = 0` and any finite-dimensional real normed space
`E`, the Bochner integral of an integrable map `Ψ : Ω → E` belongs to the exact convex hull
`convexHull ℝ (Ψ '' s)`. -/
theorem mem_convexHull_image_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : μ sᶜ = 0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ψ : Ω → E} (hΨ : Integrable Ψ μ) :
    ∫ x, Ψ x ∂μ ∈ convexHull ℝ (Ψ '' s) :=
  mem_convexHull_image_integral_aux μ (Module.finrank ℝ E) hs E rfl hΨ

private lemma dirac_integrable_and_integral_of_notMem {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Ψ Ψ_m : Ω → E}
    (hΨ_m : StronglyMeasurable Ψ_m) {N : Set Ω} (hN : MeasurableSet N)
    (hsub : {x | Ψ x ≠ Ψ_m x} ⊆ N) {a : Ω} (ha : a ∉ N) :
    Integrable Ψ (Measure.dirac a) ∧ ∫ x, Ψ x ∂(Measure.dirac a) = Ψ a := by
  have hdirac_N : Measure.dirac a N = 0 := (dirac_eq_zero_iff_notMem hN).mpr ha
  have hae : Ψ_m =ᵐ[Measure.dirac a] Ψ := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (fun _ hx ↦ hsub (Ne.symm hx)) hdirac_N
  have hint_m : Integrable Ψ_m (Measure.dirac a) := integrable_dirac' hΨ_m eNorm_lt_top
  have hΨa : Ψ a = Ψ_m a := by
    by_contra hne
    exact ha (hsub hne)
  refine ⟨hint_m.congr hae, ?_⟩
  rw [integral_congr_ae hae.symm, integral_dirac' Ψ_m a hΨ_m, hΨa]

/-- **Richter–Rogosinski Moment-Matching Theorem** (vector-valued form): for any probability measure
`μ` with `μ sᶜ = 0` and any `μ`-integrable map `Ψ : Ω → E` into a finite-dimensional real normed
space `E`, there exists a strictly positive Dirac mixture of `1 ≤ k ≤ Module.finrank ℝ E + 1`
points of `s` with the same Bochner expectation as `μ`. -/
theorem exists_finite_dirac_integral_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : μ sᶜ = 0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ψ : Ω → E} (hΨ : Integrable Ψ μ) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (ω : Fin k → Ω),
      1 ≤ k ∧ k ≤ Module.finrank ℝ E + 1 ∧
      (∀ r, 0 < w r) ∧ ∑ r, w r = 1 ∧ (∀ r, ω r ∈ s) ∧
      (finiteDiracMeasure w ω) sᶜ = 0 ∧
      Integrable Ψ (finiteDiracMeasure w ω) ∧
      ∫ x, Ψ x ∂(finiteDiracMeasure w ω) = ∫ x, Ψ x ∂μ := by
  classical
  let Ψ_m : Ω → E := hΨ.aestronglyMeasurable.mk Ψ
  have hΨ_m : StronglyMeasurable Ψ_m := hΨ.aestronglyMeasurable.stronglyMeasurable_mk
  have hΨ_ae : Ψ =ᵐ[μ] Ψ_m := hΨ.aestronglyMeasurable.ae_eq_mk
  let N_s : Set Ω := toMeasurable μ sᶜ
  let N_Ψ : Set Ω := toMeasurable μ {x | Ψ x ≠ Ψ_m x}
  let A : Set Ω := N_sᶜ ∩ N_Ψᶜ
  have hA_compl : μ Aᶜ = 0 := by
    have hEq : Aᶜ = N_s ∪ N_Ψ := by simp [A]
    rw [hEq]
    exact measure_union_null (by rw [measure_toMeasurable, hs])
      (by rw [measure_toMeasurable]; exact ae_iff.mp hΨ_ae)
  have hm_mem : ∫ x, Ψ x ∂μ ∈ convexHull ℝ (Ψ '' A) :=
    mem_convexHull_image_integral μ hA_compl hΨ
  obtain ⟨ι, _, z, w₀, hz_sub, hz_aff, hw₀_pos, hw₀_sum, hz_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hm_mem
  let k := Fintype.card ι
  let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let w : Fin k → ℝ := fun r ↦ w₀ (e r)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hw₀_sum
  have hk_le : k ≤ Module.finrank ℝ E + 1 :=
    hz_aff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hz_mem : ∀ r : Fin k, ∃ x ∈ A, Ψ x = z (e r) := fun r ↦ hz_sub (mem_range_self (e r))
  choose ω hω_A hω_eq using hz_mem
  have hω_s : ∀ r, ω r ∈ s := fun r ↦
    notMem_compl_iff.mp fun hc ↦ (hω_A r).1 (subset_toMeasurable μ sᶜ hc)
  have hcompl_zero : (finiteDiracMeasure w ω) sᶜ = 0 := by
    refine measure_mono_null (subset_toMeasurable μ sᶜ) ?_
    rw [← compl_compl (toMeasurable μ sᶜ)]
    exact finiteDiracMeasure_compl_eq_zero_of_measurableSet w
      (measurableSet_toMeasurable μ sᶜ).compl fun r ↦ (hω_A r).1
  have hdirac_Ψ : ∀ r : Fin k,
      Integrable Ψ (Measure.dirac (ω r)) ∧ ∫ x, Ψ x ∂(Measure.dirac (ω r)) = Ψ (ω r) :=
    fun r ↦ dirac_integrable_and_integral_of_notMem hΨ_m (measurableSet_toMeasurable μ _)
      (subset_toMeasurable μ _) (hω_A r).2
  have hint_ν : Integrable Ψ (finiteDiracMeasure w ω) :=
    integrable_finsetSum_measure.mpr fun r _ ↦
      (hdirac_Ψ r).1.smul_measure ENNReal.ofReal_ne_top
  have hint_eq : ∫ x, Ψ x ∂(finiteDiracMeasure w ω) = ∫ x, Ψ x ∂μ := by
    rw [finiteDiracMeasure, integral_finsetSum_measure]
    · calc
        ∑ r : Fin k, ∫ x, Ψ x ∂(ENNReal.ofReal (w r) • Measure.dirac (ω r))
          = ∑ r : Fin k, w r • z (e r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [integral_smul_measure, (hdirac_Ψ r).2,
              ENNReal.toReal_ofReal (hw₀_pos (e r)).le, hω_eq r]
        _ = ∑ i : ι, w₀ i • z i :=
            Fintype.sum_equiv e (fun r ↦ w r • z (e r)) (fun i ↦ w₀ i • z i) fun _ ↦ rfl
        _ = ∫ x, Ψ x ∂μ := hz_eq
    · exact fun r _ ↦ (hdirac_Ψ r).1.smul_measure ENNReal.ofReal_ne_top
  exact ⟨k, w, ω, hk_pos, hk_le, fun r ↦ hw₀_pos (e r),
    (Fintype.sum_equiv e w w₀ fun _ ↦ rfl).trans hw₀_sum, hω_s, hcompl_zero, hint_ν, hint_eq⟩

/-- **Richter–Rogosinski Moment-Matching Theorem** (coordinate form): for any `d` `μ`-integrable
real functions `g : Fin d → Ω → ℝ` on a probability space `(Ω, μ)` with `μ sᶜ = 0`, there exists a
strictly positive Dirac mixture of `1 ≤ k ≤ d + 1` points of `s` matching all `d` integrals. -/
theorem exists_finite_dirac_integral_pi_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : μ sᶜ = 0) {d : ℕ} {g : Fin d → Ω → ℝ}
    (hg : ∀ j, Integrable (g j) μ) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (ω : Fin k → Ω),
      1 ≤ k ∧ k ≤ d + 1 ∧
      (∀ r, 0 < w r) ∧ ∑ r, w r = 1 ∧ (∀ r, ω r ∈ s) ∧
      (finiteDiracMeasure w ω) sᶜ = 0 ∧
      ∀ j : Fin d, Integrable (g j) (finiteDiracMeasure w ω) ∧
        ∫ x, g j x ∂(finiteDiracMeasure w ω) = ∫ x, g j x ∂μ := by
  let Ψ : Ω → (Fin d → ℝ) := fun x j ↦ g j x
  have hΨ : Integrable Ψ μ := integrable_pi_iff.mpr hg
  obtain ⟨k, w, ω, hk1, hkle, hw_pos, hw_sum, hω_s, hcompl, hint_Ψ, heq_Ψ⟩ :=
    exists_finite_dirac_integral_eq μ hs hΨ
  have hkle' : k ≤ d + 1 := by simpa [Module.finrank_fin_fun] using hkle
  refine ⟨k, w, ω, hk1, hkle', hw_pos, hw_sum, hω_s, hcompl, fun j ↦ ?_⟩
  refine ⟨(integrable_pi_iff.mp hint_Ψ) j, ?_⟩
  let proj_j : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have h1 : ∫ x, g j x ∂(finiteDiracMeasure w ω) = proj_j (∫ x, Ψ x ∂(finiteDiracMeasure w ω)) :=
    proj_j.integral_comp_comm hint_Ψ
  have h2 : ∫ x, g j x ∂μ = proj_j (∫ x, Ψ x ∂μ) :=
    proj_j.integral_comp_comm hΨ
  rw [h1, heq_Ψ, h2]

/-- Topological support specialization of Richter–Rogosinski on second-countable spaces: the
`1 ≤ k ≤ d + 1` matching atoms may be chosen inside `μ.support`. -/
theorem exists_finite_dirac_support_integral_pi_eq {Ω : Type*} [TopologicalSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} {g : Fin d → Ω → ℝ}
    (hg : ∀ j, Integrable (g j) μ) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (ω : Fin k → Ω),
      1 ≤ k ∧ k ≤ d + 1 ∧
      (∀ r, 0 < w r) ∧ ∑ r, w r = 1 ∧ (∀ r, ω r ∈ μ.support) ∧
      ∀ j : Fin d, Integrable (g j) (finiteDiracMeasure w ω) ∧
        ∫ x, g j x ∂(finiteDiracMeasure w ω) = ∫ x, g j x ∂μ := by
  obtain ⟨k, w, ω, hk1, hkle, hw_pos, hw_sum, hω_supp, -, hmom⟩ :=
    exists_finite_dirac_integral_pi_eq μ (s := μ.support) Measure.measure_compl_support hg
  exact ⟨k, w, ω, hk1, hkle, hw_pos, hw_sum, hω_supp, hmom⟩

end RichterRogosinski

/-! ### Simplex kernel pivot and moment-constrained linear optimization -/

section SimplexPivot

private lemma exists_nonzero_ker_mass_moments {k m : ℕ} (hk : m + 1 < k)
    (mass : Fin k → ℝ) (mom : Fin m → Fin k → ℝ) :
    ∃ u : Fin k → ℝ, u ≠ 0 ∧ ∑ r, u r * mass r = 0 ∧ ∀ j : Fin m, ∑ r, u r * mom j r = 0 := by
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun u ↦ Fin.snoc (fun j : Fin m ↦ ∑ r, u r * mom j r) (∑ r, u r * mass r)
      map_add' := fun u v ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
          simp [Fin.snoc, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
          simp [Fin.snoc, mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective L := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨u, hu_ker, hu_ne⟩ := hnot_inj
  rw [LinearMap.mem_ker] at hu_ker
  exact ⟨u, hu_ne, by simpa [L] using congrFun hu_ker (Fin.last m),
    fun j ↦ by simpa [L] using congrFun hu_ker (Fin.castSucc j)⟩

private lemma simplex_kernel_pivot {k₀ m : ℕ} (hk₀_pos : 1 ≤ k₀) (hk₀_le : k₀ ≤ m + 2)
    {w₀ : Fin k₀ → ℝ} (hw₀_pos : ∀ r, 0 < w₀ r) (hw₀_sum : ∑ r, w₀ r = 1)
    (val_g : Fin m → Fin k₀ → ℝ) (val_φ : Fin k₀ → ℝ) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (idx : Fin k → Fin k₀),
      1 ≤ k ∧ k ≤ m + 1 ∧ (∀ r, 0 < w r) ∧ ∑ r, w r = 1 ∧
      (∀ j : Fin m, ∑ r, w r * val_g j (idx r) = ∑ r, w₀ r * val_g j r) ∧
      ∑ r, w r * val_φ (idx r) ≤ ∑ r, w₀ r * val_φ r := by
  classical
  by_cases hk₀_small : k₀ ≤ m + 1
  · exact ⟨k₀, w₀, id, hk₀_pos, hk₀_small, hw₀_pos, hw₀_sum, fun _ ↦ rfl, le_rfl⟩
  · obtain ⟨u₀, hu₀_ne, hu₀_mass, hu₀_mom⟩ :=
      exists_nonzero_ker_mass_moments (Nat.lt_of_not_ge hk₀_small) (fun _ ↦ (1 : ℝ)) val_g
    simp only [mul_one] at hu₀_mass
    let u : Fin k₀ → ℝ := if 0 ≤ ∑ r, u₀ r * val_φ r then u₀ else -u₀
    have hu_ne : u ≠ 0 := by dsimp only [u]; split_ifs <;> simp [hu₀_ne]
    have hu_mass : ∑ r, u r = 0 := by dsimp only [u]; split_ifs <;> simp [hu₀_mass]
    have hu_mom : ∀ j : Fin m, ∑ r, u r * val_g j r = 0 := fun j ↦ by
      dsimp only [u]; split_ifs <;> simp [neg_mul, Finset.sum_neg_distrib, hu₀_mom j]
    have hu_φ : 0 ≤ ∑ r, u r * val_φ r := by
      dsimp only [u]; split_ifs with hφ_sign
      · exact hφ_sign
      · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; linarith
    have hu_exists_pos : ∃ r : Fin k₀, 0 < u r := by
      by_contra hnonpos; push Not at hnonpos
      exact hu_ne <| funext fun r ↦
        (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hnonpos i).mp hu_mass r (Finset.mem_univ r)
    let S : Finset (Fin k₀) := {r | 0 < u r}
    have hS_ne : S.Nonempty :=
      let ⟨r, hr⟩ := hu_exists_pos; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    obtain ⟨r₀, hr₀_S, hr₀_min⟩ := S.exists_min_image (fun r ↦ w₀ r / u r) hS_ne
    have hu_r₀ : 0 < u r₀ := (Finset.mem_filter.mp hr₀_S).2
    let step : ℝ := w₀ r₀ / u r₀
    have hstep_pos : 0 < step := div_pos (hw₀_pos r₀) hu_r₀
    let w₁ : Fin k₀ → ℝ := fun r ↦ w₀ r - step * u r
    have hw₁_r₀ : w₁ r₀ = 0 := by simp [w₁, step, div_mul_cancel₀ _ hu_r₀.ne']
    have hw₁_nonneg : ∀ r : Fin k₀, 0 ≤ w₁ r := fun r ↦ by
      by_cases hr : 0 < u r
      · have hmul : step * u r ≤ w₀ r :=
          (le_div_iff₀ hr).mp (hr₀_min r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩))
        linarith
      · have hmul : step * u r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hstep_pos.le (not_lt.mp hr)
        linarith [hw₀_pos r]
    have hw₁_sum : ∑ r, w₁ r = 1 := by
      simp [w₁, Finset.sum_sub_distrib, ← Finset.mul_sum, hw₀_sum, hu_mass]
    have hw₁_mom : ∀ j : Fin m, ∑ r, w₁ r * val_g j r = ∑ r, w₀ r * val_g j r := fun j ↦ by
      calc
        ∑ r, (w₀ r - step * u r) * val_g j r
          = ∑ r, w₀ r * val_g j r - step * ∑ r, u r * val_g j r := by
            simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = ∑ r, w₀ r * val_g j r := by rw [hu_mom j, mul_zero, sub_zero]
    have hw₁_φ : ∑ r, w₁ r * val_φ r ≤ ∑ r, w₀ r * val_φ r := by
      have hstep_φ : 0 ≤ step * ∑ r, u r * val_φ r := mul_nonneg hstep_pos.le hu_φ
      calc
        ∑ r, (w₀ r - step * u r) * val_φ r
          = ∑ r, w₀ r * val_φ r - step * ∑ r, u r * val_φ r := by
            simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ ≤ ∑ r, w₀ r * val_φ r := by linarith
    let P : Finset (Fin k₀) := {r | w₁ r ≠ 0}
    have hr₀_notMem : r₀ ∉ P := by simp [P, hw₁_r₀]
    have hP_card_lt : P.card < k₀ := by
      calc
        P.card < (Finset.univ : Finset (Fin k₀)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ P, fun hEq ↦ hr₀_notMem (hEq ▸ Finset.mem_univ r₀)⟩)
        _ = k₀ := Finset.card_fin k₀
    have hP_sum : ∑ r ∈ P, w₁ r = 1 := by rw [Finset.sum_filter_ne_zero, hw₁_sum]
    have hP_pos : 1 ≤ P.card := by
      by_contra h0
      have hempty : P = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [hempty] at hP_sum
    let eP : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
    let w' : Fin P.card → ℝ := fun r ↦ w₁ (eP r)
    let idx : Fin P.card → Fin k₀ := fun r ↦ (eP r : Fin k₀)
    have hw'_pos : ∀ r, 0 < w' r := fun r ↦
      (hw₁_nonneg (eP r)).lt_of_ne' (Finset.mem_filter.mp (eP r).property).2
    have hw'_sum : ∑ r, w' r = 1 := by
      calc
        ∑ r : Fin P.card, w' r = ∑ x : P, w₁ x :=
          Fintype.sum_equiv eP w' (fun x : P ↦ w₁ x) fun _ ↦ rfl
        _ = ∑ r ∈ P, w₁ r := Finset.sum_coe_sort P w₁
        _ = 1 := hP_sum
    refine ⟨P.card, w', idx, hP_pos, by omega, hw'_pos, hw'_sum, fun j ↦ ?_, ?_⟩
    · calc
        ∑ r : Fin P.card, w' r * val_g j (idx r)
          = ∑ x : P, w₁ x * val_g j x :=
            Fintype.sum_equiv eP _ (fun x : P ↦ w₁ x * val_g j x) fun _ ↦ rfl
        _ = ∑ r ∈ P, w₁ r * val_g j r := Finset.sum_coe_sort P (fun r ↦ w₁ r * val_g j r)
        _ = ∑ r : Fin k₀, w₁ r * val_g j r :=
            Finset.sum_subset (Finset.subset_univ P) fun r _ hrP ↦ by
              have hr0 : w₁ r = 0 := by simpa [P] using hrP
              simp [hr0]
        _ = ∑ r : Fin k₀, w₀ r * val_g j r := hw₁_mom j
    · calc
        ∑ r : Fin P.card, w' r * val_φ (idx r)
          = ∑ x : P, w₁ x * val_φ x :=
            Fintype.sum_equiv eP _ (fun x : P ↦ w₁ x * val_φ x) fun _ ↦ rfl
        _ = ∑ r ∈ P, w₁ r * val_φ r := Finset.sum_coe_sort P (fun r ↦ w₁ r * val_φ r)
        _ = ∑ r : Fin k₀, w₁ r * val_φ r :=
            Finset.sum_subset (Finset.subset_univ P) fun r _ hrP ↦ by
              have hr0 : w₁ r = 0 := by simpa [P] using hrP
              simp [hr0]
        _ ≤ ∑ r : Fin k₀, w₀ r * val_φ r := hw₁_φ

/-- **Simplex Kernel Pivot Theorem**: given `m` integrable moment functions `g : Fin m → Ω → ℝ` and
an integrable objective `φ : Ω → ℝ` on a probability space `(Ω, μ)` with `μ sᶜ = 0`, there exists a
strictly positive Dirac mixture `ν` of `1 ≤ k ≤ m + 1` points of `s` that preserves all `m`
moments of `g` with equality while achieving `∫ x, φ x ∂ν ≤ ∫ x, φ x ∂μ`. -/
theorem exists_finite_dirac_integral_eq_and_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : μ sᶜ = 0) {m : ℕ} {g : Fin m → Ω → ℝ}
    (hg : ∀ j, Integrable (g j) μ) {φ : Ω → ℝ} (hφ : Integrable φ μ) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (ω : Fin k → Ω),
      1 ≤ k ∧ k ≤ m + 1 ∧
      (∀ r, 0 < w r) ∧ ∑ r, w r = 1 ∧ (∀ r, ω r ∈ s) ∧
      (finiteDiracMeasure w ω) sᶜ = 0 ∧
      (∀ j : Fin m, Integrable (g j) (finiteDiracMeasure w ω) ∧
        ∫ x, g j x ∂(finiteDiracMeasure w ω) = ∫ x, g j x ∂μ) ∧
      Integrable φ (finiteDiracMeasure w ω) ∧
      ∫ x, φ x ∂(finiteDiracMeasure w ω) ≤ ∫ x, φ x ∂μ := by
  classical
  let G : Fin (m + 1) → Ω → ℝ := Fin.snoc g φ
  have hG : ∀ i : Fin (m + 1), Integrable (G i) μ := fun i ↦
    Fin.lastCases (by simpa [G] using hφ) (fun j ↦ by simpa [G] using hg j) i
  let G_m : ∀ i : Fin (m + 1), Ω → ℝ := fun i ↦ (hG i).aestronglyMeasurable.mk (G i)
  let N_s : Set Ω := toMeasurable μ sᶜ
  let N_G : Fin (m + 1) → Set Ω := fun i ↦ toMeasurable μ {x | G i x ≠ G_m i x}
  let A : Set Ω := N_sᶜ ∩ ⋂ i : Fin (m + 1), (N_G i)ᶜ
  have hA_compl : μ Aᶜ = 0 := by
    have hEq : Aᶜ = N_s ∪ ⋃ i : Fin (m + 1), N_G i := by simp [A, compl_iInter]
    rw [hEq]
    refine measure_union_null (by rw [measure_toMeasurable, hs])
      (measure_iUnion_null_iff.mpr fun i ↦ ?_)
    rw [measure_toMeasurable]
    exact ae_iff.mp (hG i).aestronglyMeasurable.ae_eq_mk
  obtain ⟨k₀, w₀, ω₀, hk₀_pos, hk₀_le, hw₀_pos, hw₀_sum, hω₀_A, -, hG_eq⟩ :=
    exists_finite_dirac_integral_pi_eq μ hA_compl hG
  have hdirac_G : ∀ (i : Fin (m + 1)) (r : Fin k₀),
      Integrable (G i) (Measure.dirac (ω₀ r)) ∧
        ∫ x, G i x ∂(Measure.dirac (ω₀ r)) = G i (ω₀ r) := fun i r ↦
    dirac_integrable_and_integral_of_notMem
      (hG i).aestronglyMeasurable.stronglyMeasurable_mk
      (measurableSet_toMeasurable μ _) (subset_toMeasurable μ _)
      (mem_iInter.mp (hω₀_A r).2 i)
  have hsum_G : ∀ i : Fin (m + 1), ∑ r : Fin k₀, w₀ r * G i (ω₀ r) = ∫ x, G i x ∂μ := fun i ↦ by
    rw [← (hG_eq i).2, finiteDiracMeasure, integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_smul_measure, (hdirac_G i r).2, ENNReal.toReal_ofReal (hw₀_pos r).le,
        smul_eq_mul]
    · exact fun r _ ↦ (hdirac_G i r).1.smul_measure ENNReal.ofReal_ne_top
  obtain ⟨k, w, idx, hk1, hkle, hw_pos, hw_sum, hmom_eq, hφ_le⟩ :=
    simplex_kernel_pivot hk₀_pos hk₀_le hw₀_pos hw₀_sum
      (fun j r ↦ g j (ω₀ r)) (fun r ↦ φ (ω₀ r))
  let ω : Fin k → Ω := fun r ↦ ω₀ (idx r)
  have hω_s : ∀ r, ω r ∈ s := fun r ↦
    notMem_compl_iff.mp fun hc ↦ (hω₀_A (idx r)).1 (subset_toMeasurable μ sᶜ hc)
  have hcompl : (finiteDiracMeasure w ω) sᶜ = 0 := by
    refine measure_mono_null (subset_toMeasurable μ sᶜ) ?_
    rw [← compl_compl (toMeasurable μ sᶜ)]
    exact finiteDiracMeasure_compl_eq_zero_of_measurableSet w
      (measurableSet_toMeasurable μ sᶜ).compl fun r ↦ (hω₀_A (idx r)).1
  have eval_G : ∀ i : Fin (m + 1), Integrable (G i) (finiteDiracMeasure w ω) ∧
      ∫ x, G i x ∂(finiteDiracMeasure w ω) = ∑ r : Fin k, w r * G i (ω r) := fun i ↦ by
    refine ⟨integrable_finsetSum_measure.mpr fun r _ ↦
      (hdirac_G i (idx r)).1.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    rw [finiteDiracMeasure, integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_smul_measure, (hdirac_G i (idx r)).2,
        ENNReal.toReal_ofReal (hw_pos r).le, smul_eq_mul]
    · exact fun r _ ↦ (hdirac_G i (idx r)).1.smul_measure ENNReal.ofReal_ne_top
  refine ⟨k, w, ω, hk1, hkle, hw_pos, hw_sum, hω_s, hcompl, fun j ↦ ?_, ?_, ?_⟩
  · have hgj : ∑ r, w₀ r * g j (ω₀ r) = ∫ x, g j x ∂μ := by
      simpa [G] using hsum_G (Fin.castSucc j)
    simpa [G, ω, hmom_eq j, hgj] using eval_G (Fin.castSucc j)
  · simpa [G] using (eval_G (Fin.last m)).1
  · have hlast := (eval_G (Fin.last m)).2
    simp only [G, Fin.snoc_last] at hlast
    have hφ0 : ∑ r, w₀ r * φ (ω₀ r) = ∫ x, φ x ∂μ := by simpa [G] using hsum_G (Fin.last m)
    exact hlast.trans_le (hφ_le.trans_eq hφ0)

section OptimizationCorollaries

variable {Ω : Type*} [TopologicalSpace Ω] [T1Space Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {m : ℕ} {s : Set Ω} {g : Fin m → Ω → ℝ} {c : Fin m → ℝ}

/-- On a `T₁` space where open sets are measurable, `momentInequalitySet s g c` is nonempty if and
only if it contains a measure whose topological support has extended cardinality at most `m + 1`. -/
theorem nonempty_encard_support_le_iff_momentInequalitySet :
    {μ ∈ momentInequalitySet s g c | μ.support.encard ≤ (m + 1 : ℕ)}.Nonempty ↔
      (momentInequalitySet s g c).Nonempty := by
  refine ⟨fun ⟨μ, hμ, _⟩ ↦ ⟨μ, hμ⟩, ?_⟩
  rintro ⟨μ, hprob, hs, hg⟩
  obtain ⟨k, w, ω, -, hkle, hw_pos, hw_sum, _, hcompl, hmom⟩ :=
    exists_finite_dirac_integral_pi_eq μ hs fun j ↦ (hg j).1
  refine ⟨finiteDiracMeasure w ω, ⟨?_, hcompl, fun j ↦ ⟨(hmom j).1, (hmom j).2.trans_le (hg j).2⟩⟩,
    (encard_support_finiteDiracMeasure_le w ω).trans (Nat.cast_le.mpr hkle)⟩
  exact isProbabilityMeasure_finiteDiracMeasure (fun r ↦ (hw_pos r).le) hw_sum ω

/-- On a `T₁` space where open sets are measurable, `momentEqualitySet s g c` is nonempty if and
only if it contains a measure whose topological support has extended cardinality at most `m + 1`. -/
theorem nonempty_encard_support_le_iff_momentEqualitySet :
    {μ ∈ momentEqualitySet s g c | μ.support.encard ≤ (m + 1 : ℕ)}.Nonempty ↔
      (momentEqualitySet s g c).Nonempty := by
  refine ⟨fun ⟨μ, hμ, _⟩ ↦ ⟨μ, hμ⟩, ?_⟩
  rintro ⟨μ, hprob, hs, hg⟩
  obtain ⟨k, w, ω, -, hkle, hw_pos, hw_sum, _, hcompl, hmom⟩ :=
    exists_finite_dirac_integral_pi_eq μ hs fun j ↦ (hg j).1
  refine ⟨finiteDiracMeasure w ω, ⟨?_, hcompl, fun j ↦ ⟨(hmom j).1, (hmom j).2.trans (hg j).2⟩⟩,
    (encard_support_finiteDiracMeasure_le w ω).trans (Nat.cast_le.mpr hkle)⟩
  exact isProbabilityMeasure_finiteDiracMeasure (fun r ↦ (hw_pos r).le) hw_sum ω

/-- Minimizing an integrable linear objective `μ ↦ ∫ x, φ x ∂μ` over `momentInequalitySet s g c`
has the same infimum when restricted to measures with `μ.support.encard ≤ m + 1`. -/
theorem sInf_momentInequalitySet_eq_sInf_encard_support_le {φ : Ω → ℝ}
    (hφ : ∀ μ ∈ momentInequalitySet s g c, Integrable φ μ) :
    sInf ((fun μ ↦ ∫ x, φ x ∂μ) '' momentInequalitySet s g c) =
      sInf ((fun μ ↦ ∫ x, φ x ∂μ) ''
        {μ ∈ momentInequalitySet s g c | μ.support.encard ≤ (m + 1 : ℕ)}) := by
  let M := momentInequalitySet s g c
  let M₀ := {μ ∈ M | μ.support.encard ≤ (m + 1 : ℕ)}
  let F : Measure Ω → ℝ := fun μ ↦ ∫ x, φ x ∂μ
  have hdom : ∀ μ ∈ M, ∃ ν ∈ M₀, F ν ≤ F μ := by
    intro μ hμ
    have ⟨hprob, hs, hg⟩ := hμ
    obtain ⟨k, w, ω, -, hkle, hw_pos, hw_sum, _, hcompl, hmom, _, hφ_le⟩ :=
      exists_finite_dirac_integral_eq_and_le μ hs (fun j ↦ (hg j).1) (hφ μ hμ)
    refine ⟨finiteDiracMeasure w ω,
      ⟨⟨isProbabilityMeasure_finiteDiracMeasure (fun r ↦ (hw_pos r).le) hw_sum ω, hcompl,
        fun j ↦ ⟨(hmom j).1, (hmom j).2.trans_le (hg j).2⟩⟩,
        (encard_support_finiteDiracMeasure_le w ω).trans (Nat.cast_le.mpr hkle)⟩, hφ_le⟩
  rcases M.eq_empty_or_nonempty with hM_empty | hM_ne
  · simp [M, hM_empty]
  · by_cases hbdd : BddBelow (F '' M)
    · have hM₀_ne : M₀.Nonempty := nonempty_encard_support_le_iff_momentInequalitySet.mpr hM_ne
      have hbdd₀ : BddBelow (F '' M₀) := hbdd.mono (image_mono fun _ hx ↦ hx.1)
      refine le_antisymm (csInf_le_csInf hbdd (hM₀_ne.image F) (image_mono fun _ hx ↦ hx.1)) ?_
      refine le_csInf (hM_ne.image F) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      obtain ⟨ν, hν, hν_le⟩ := hdom μ hμ
      exact (csInf_le hbdd₀ ⟨ν, hν, rfl⟩).trans hν_le
    · have hnot_bdd₀ : ¬ BddBelow (F '' M₀) := by
        rintro ⟨b, hb⟩
        refine hbdd ⟨b, ?_⟩
        rintro _ ⟨μ, hμ, rfl⟩
        obtain ⟨ν, hν, hν_le⟩ := hdom μ hμ
        exact (hb ⟨ν, hν, rfl⟩).trans hν_le
      rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hnot_bdd₀]

/-- Attainment transfer: if `v` is the minimum value (`IsLeast`) of `μ ↦ ∫ x, φ x ∂μ` over
`momentInequalitySet s g c` and `φ` is integrable on `momentInequalitySet s g c`, then `v` is also
attained as the minimum value over the finite-support subset `{μ | μ.support.encard ≤ m + 1}`. -/
theorem isLeast_encard_support_le_of_isLeast_momentInequalitySet {φ : Ω → ℝ}
    (hφ : ∀ μ ∈ momentInequalitySet s g c, Integrable φ μ) {v : ℝ}
    (hv : IsLeast ((fun μ ↦ ∫ x, φ x ∂μ) '' momentInequalitySet s g c) v) :
    IsLeast ((fun μ ↦ ∫ x, φ x ∂μ) ''
      {μ ∈ momentInequalitySet s g c | μ.support.encard ≤ (m + 1 : ℕ)}) v := by
  obtain ⟨⟨μ, hμ, rfl⟩, hlb⟩ := hv
  have ⟨hprob, hs, hg⟩ := hμ
  obtain ⟨k, w, ω, -, hkle, hw_pos, hw_sum, _, hcompl, hmom, _, hφ_le⟩ :=
    exists_finite_dirac_integral_eq_and_le μ hs (fun j ↦ (hg j).1) (hφ μ hμ)
  let ν := finiteDiracMeasure w ω
  have hν_M : ν ∈ momentInequalitySet s g c :=
    ⟨isProbabilityMeasure_finiteDiracMeasure (fun r ↦ (hw_pos r).le) hw_sum ω, hcompl,
      fun j ↦ ⟨(hmom j).1, (hmom j).2.trans_le (hg j).2⟩⟩
  have hν_supp : ν.support.encard ≤ (m + 1 : ℕ) :=
    (encard_support_finiteDiracMeasure_le w ω).trans (Nat.cast_le.mpr hkle)
  have heq_ν : ∫ x, φ x ∂ν = ∫ x, φ x ∂μ := le_antisymm hφ_le (hlb ⟨ν, hν_M, rfl⟩)
  refine ⟨⟨ν, ⟨hν_M, hν_supp⟩, heq_ν⟩, ?_⟩
  rintro _ ⟨η, ⟨hη, -⟩, rfl⟩
  exact hlb ⟨η, hη, rfl⟩

end OptimizationCorollaries

end SimplexPivot

/-! ### Winkler's extreme point support theorem -/

section Winkler

private lemma exists_pairwise_disjoint_isOpen_of_injective {Ω : Type*} [TopologicalSpace Ω]
    [T2Space Ω] {n : ℕ} {x : Fin n → Ω} (hx : Function.Injective x) :
    ∃ U : Fin n → Set Ω, (∀ i, IsOpen (U i)) ∧ (∀ i, x i ∈ U i) ∧
      Pairwise (fun i j ↦ Disjoint (U i) (U j)) := by
  classical
  have hsep : ∀ i j : Fin n, ∃ A B : Set Ω,
      (i ≠ j → IsOpen A ∧ IsOpen B ∧ x i ∈ A ∧ x j ∈ B ∧ Disjoint A B) := fun i j ↦ by
    by_cases hij : i = j
    · exact ⟨univ, univ, fun hne ↦ absurd hij hne⟩
    · obtain ⟨A, B, hA, hB, hxi, hxj, hdisj⟩ := t2_separation (hx.ne hij)
      exact ⟨A, B, fun _ ↦ ⟨hA, hB, hxi, hxj, hdisj⟩⟩
  choose A B hAB using hsep
  let U : Fin n → Set Ω := fun i ↦
    (⋂ j ∈ ({j : Fin n | i ≠ j} : Set (Fin n)), A i j) ∩
      (⋂ j ∈ ({j : Fin n | j ≠ i} : Set (Fin n)), B j i)
  refine ⟨U, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · exact IsOpen.inter
      ((toFinite {j : Fin n | i ≠ j}).isOpen_biInter fun j hj ↦ (hAB i j hj).1)
      ((toFinite {j : Fin n | j ≠ i}).isOpen_biInter fun j hj ↦ (hAB j i hj).2.1)
  · exact ⟨mem_iInter₂.mpr fun j hij ↦ (hAB i j hij).2.2.1,
      mem_iInter₂.mpr fun j hji ↦ (hAB j i hji).2.2.2.1⟩
  · exact Disjoint.mono (inter_subset_left.trans (iInter₂_subset j hij))
      (inter_subset_right.trans (iInter₂_subset i hij)) (hAB i j hij).2.2.2.2

private lemma withDensity_perturb_mem_momentEqualitySet {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {s : Set Ω} {g : Fin m → Ω → ℝ} {c : Fin m → ℝ} {μ : Measure Ω}
    (hμ : μ ∈ momentEqualitySet s g c) {h : Ω → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable h μ) (hh_zero : ∫ ω, h ω ∂μ = 0)
    (hh_mom : ∀ j : Fin m, Integrable (fun ω ↦ h ω * g j ω) μ ∧ ∫ ω, h ω * g j ω ∂μ = 0)
    {σ : ℝ} (hσ_le : ∀ ω, |σ * h ω| ≤ 1 / 2) :
    μ.withDensity (fun ω ↦ ENNReal.ofReal (1 + σ * h ω)) ∈ momentEqualitySet s g c := by
  obtain ⟨hprob, hs, hg⟩ := hμ
  have hρ_nonneg : ∀ ω, 0 ≤ 1 + σ * h ω := fun ω ↦ by
    linarith [neg_abs_le (σ * h ω), hσ_le ω]
  have hρ_meas : Measurable (fun ω ↦ 1 + σ * h ω) := measurable_const.add (hh_meas.const_mul σ)
  have hρ_int : Integrable (fun ω ↦ 1 + σ * h ω) μ :=
    (integrable_const 1).add (hh_int.const_mul σ)
  have hρ_integral : ∫ ω, (1 + σ * h ω) ∂μ = 1 := by
    rw [integral_add (integrable_const 1) (hh_int.const_mul σ), integral_const,
      integral_const_mul, hh_zero]
    simp
  refine ⟨⟨?_⟩, withDensity_absolutelyContinuous μ _ hs, fun j ↦ ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nonneg), hρ_integral,
      ENNReal.ofReal_one]
  · have hf_meas : Measurable (fun ω ↦ ENNReal.ofReal (1 + σ * h ω)) := hρ_meas.ennreal_ofReal
    have hf_lt : ∀ᵐ ω ∂μ, ENNReal.ofReal (1 + σ * h ω) < ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    have hprod_int : Integrable (fun ω ↦ g j ω * (1 + σ * h ω)) μ := by
      have hrew : (fun ω ↦ g j ω * (1 + σ * h ω)) = fun ω ↦ g j ω + σ * (h ω * g j ω) := by
        ext ω; ring
      rw [hrew]
      exact (hg j).1.add ((hh_mom j).1.const_mul σ)
    have hint_j : Integrable (g j) (μ.withDensity (fun ω ↦ ENNReal.ofReal (1 + σ * h ω))) := by
      rw [integrable_withDensity_iff hf_meas hf_lt]
      refine hprod_int.congr (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hρ_nonneg ω)]
    refine ⟨hint_j, ?_⟩
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt]
    have hcongr : (fun ω ↦ (ENNReal.ofReal (1 + σ * h ω)).toReal • g j ω) =
        fun ω ↦ g j ω + σ * (h ω * g j ω) := by
      ext ω; rw [ENNReal.toReal_ofReal (hρ_nonneg ω), smul_eq_mul]; ring
    rw [hcongr, integral_add (hg j).1 ((hh_mom j).1.const_mul σ), integral_const_mul,
      (hh_mom j).2, mul_zero, add_zero]
    exact (hg j).2

/-- **Winkler's Extreme Point Theorem** (`momentEqualitySet` form): on any Hausdorff topological
space `Ω` whose open sets are measurable, every midpoint-extreme probability measure `μ` of
`momentEqualitySet s g c` has topological support of extended cardinality at most `m + 1`. -/
theorem encard_support_le_of_extreme_momentEqualitySet {Ω : Type*} [TopologicalSpace Ω]
    [T2Space Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {m : ℕ} {s : Set Ω}
    {g : Fin m → Ω → ℝ} {c : Fin m → ℝ} {μ : Measure Ω} (hμ : μ ∈ momentEqualitySet s g c)
    (hextr : ∀ μ₁ ∈ momentEqualitySet s g c, ∀ μ₂ ∈ momentEqualitySet s g c,
      (1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂ = μ → μ₁ = μ) :
    μ.support.encard ≤ (m + 1 : ℕ) := by
  classical
  have ⟨hprob, hs, hg⟩ := hμ
  by_contra hlt
  have hge : ((m + 2 : ℕ) : ℕ∞) ≤ μ.support.encard := by
    cases hcard : μ.support.encard with
    | top => exact le_top
    | coe n =>
      rw [hcard] at hlt
      exact Nat.cast_le.mpr (by exact_mod_cast not_le.mp hlt)
  obtain ⟨x, hx_supp, hx_inj⟩ := (le_encard_iff_exists_fin_injective μ.support (m + 2)).mp hge
  obtain ⟨U, hU_open, hxU, hU_disj⟩ := exists_pairwise_disjoint_isOpen_of_injective hx_inj
  have hU_meas : ∀ i, MeasurableSet (U i) := fun i ↦ (hU_open i).measurableSet
  have hU_pos : ∀ i, 0 < μ (U i) := fun i ↦ by
    have hmem := hx_supp i
    rw [Measure.support_eq_forall_isOpen] at hmem
    exact hmem (U i) (hxU i) (hU_open i)
  obtain ⟨α, hα_ne, hα_mass, hα_mom⟩ :=
    exists_nonzero_ker_mass_moments (Nat.lt_succ_self (m + 1))
      (fun i ↦ μ.real (U i)) (fun j i ↦ ∫ ω in U i, g j ω ∂μ)
  let h : Ω → ℝ := fun ω ↦ ∑ i : Fin (m + 2), α i * (U i).indicator 1 ω
  have hh_meas : Measurable h :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.indicator (hU_meas i)).const_mul (α i)
  let M : ℝ := 1 + ∑ i : Fin (m + 2), |α i|
  have hM_pos : 0 < M := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (α i)]
  let ε : ℝ := 1 / (2 * M)
  have hε_pos : 0 < ε := by positivity
  have hεh_le : ∀ ω : Ω, |ε * h ω| ≤ 1 / 2 := fun ω ↦ by
    have hh_le : |h ω| ≤ M := by
      calc
        |h ω| ≤ ∑ i : Fin (m + 2), |α i * (U i).indicator (1 : Ω → ℝ) ω| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (m + 2), |α i| := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; by_cases hω : ω ∈ U i <;> simp [hω]
        _ ≤ M := by linarith
    rw [abs_mul, abs_of_pos hε_pos]
    calc
      ε * |h ω| ≤ ε * M := mul_le_mul_of_nonneg_left hh_le hε_pos.le
      _ = 1 / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
  have hh_int : Integrable h μ ∧ ∫ ω, h ω ∂μ = 0 := by
    have hi : ∀ i : Fin (m + 2),
        Integrable (fun ω ↦ α i * (U i).indicator (1 : Ω → ℝ) ω) μ := fun i ↦
      ((integrable_const (1 : ℝ)).indicator (hU_meas i)).const_mul (α i)
    refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ hi i, ?_⟩
    rw [integral_finsetSum Finset.univ fun i _ ↦ hi i]
    calc
      ∑ i : Fin (m + 2), ∫ ω, α i * (U i).indicator (1 : Ω → ℝ) ω ∂μ
        = ∑ i : Fin (m + 2), α i * μ.real (U i) := Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_const_mul, integral_indicator_one (hU_meas i)]
      _ = 0 := hα_mass
  have hh_mom : ∀ j : Fin m, Integrable (fun ω ↦ h ω * g j ω) μ ∧
      ∫ ω, h ω * g j ω ∂μ = 0 := fun j ↦ by
    have hij : ∀ i : Fin (m + 2),
        Integrable (fun ω ↦ α i * (U i).indicator (g j) ω) μ := fun i ↦
      ((hg j).1.indicator (hU_meas i)).const_mul (α i)
    have hfun : (fun ω ↦ h ω * g j ω) =
        fun ω ↦ ∑ i : Fin (m + 2), α i * (U i).indicator (g j) ω := by
      ext ω; simp only [h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hω : ω ∈ U i <;> simp [hω]
    rw [hfun]
    refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ hij i, ?_⟩
    rw [integral_finsetSum Finset.univ fun i _ ↦ hij i]
    calc
      ∑ i : Fin (m + 2), ∫ ω, α i * (U i).indicator (g j) ω ∂μ
        = ∑ i : Fin (m + 2), α i * ∫ ω in U i, g j ω ∂μ := Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_const_mul, integral_indicator (hU_meas i)]
      _ = 0 := hα_mom j
  let μPos := μ.withDensity (fun ω ↦ ENNReal.ofReal (1 + ε * h ω))
  let μNeg := μ.withDensity (fun ω ↦ ENNReal.ofReal (1 + -ε * h ω))
  have hPos_mem : μPos ∈ momentEqualitySet s g c :=
    withDensity_perturb_mem_momentEqualitySet hμ hh_meas hh_int.1 hh_int.2 hh_mom hεh_le
  have hNeg_mem : μNeg ∈ momentEqualitySet s g c :=
    withDensity_perturb_mem_momentEqualitySet hμ hh_meas hh_int.1 hh_int.2 hh_mom fun ω ↦ by
      simpa [neg_mul] using hεh_le ω
  have hmeas_pos : Measurable (fun ω ↦ ENNReal.ofReal (1 + ε * h ω)) := by fun_prop
  have hmeas_neg : Measurable (fun ω ↦ ENNReal.ofReal (1 + -ε * h ω)) := by fun_prop
  have hmid : (1 / 2 : ℝ≥0∞) • μPos + (1 / 2 : ℝ≥0∞) • μNeg = μ := by
    ext E hE
    simp only [add_apply, smul_apply, smul_eq_mul, μPos, μNeg, withDensity_apply _ hE]
    rw [← lintegral_const_mul _ hmeas_pos, ← lintegral_const_mul _ hmeas_neg,
      ← lintegral_add_left (hmeas_pos.const_mul _)]
    have hpt : ∀ ω : Ω,
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 + ε * h ω) +
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 + -ε * h ω) = 1 := fun ω ↦ by
      have habs := hεh_le ω
      have h1 : 0 ≤ 1 + ε * h ω := by linarith [neg_abs_le (ε * h ω)]
      have h2 : 0 ≤ 1 + -ε * h ω := by linarith [le_abs_self (ε * h ω)]
      have half_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos two_pos]; simp
      rw [half_eq, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
      exact ENNReal.ofReal_one
    simp_rw [hpt, lintegral_one, Measure.restrict_apply_univ]
  have heq_pos : μPos = μ := hextr μPos hPos_mem μNeg hNeg_mem hmid
  have hα_exists : ∃ i₀ : Fin (m + 2), α i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hα_ne (funext hall)
  obtain ⟨i₀, hα_i₀⟩ := hα_exists
  have h_on_Ui₀ : ∀ ω ∈ U i₀, h ω = α i₀ := fun ω hω ↦ by
    simp only [h]
    rw [Finset.sum_eq_single i₀]
    · simp [hω]
    · intro i _ hi
      have hnot : ω ∉ U i := disjoint_left.mp (hU_disj hi.symm) hω
      simp [hnot]
    · simp
  have hμPos_Ui₀ : μPos (U i₀) = ENNReal.ofReal (1 + ε * α i₀) * μ (U i₀) := by
    simp only [μPos, withDensity_apply _ (hU_meas i₀)]
    have hset : ∫⁻ ω in U i₀, ENNReal.ofReal (1 + ε * h ω) ∂μ =
        ∫⁻ _ in U i₀, ENNReal.ofReal (1 + ε * α i₀) ∂μ :=
      setLIntegral_congr_fun (hU_meas i₀) fun ω hω ↦ by rw [h_on_Ui₀ ω hω]
    rw [hset, setLIntegral_const]
  have h_eval := congrArg (fun ν : Measure Ω ↦ (ν (U i₀)).toReal) heq_pos
  simp only [hμPos_Ui₀, ENNReal.toReal_mul] at h_eval
  have hUi₀_pos_real : 0 < (μ (U i₀)).toReal :=
    ENNReal.toReal_pos (hU_pos i₀).ne' (measure_ne_top μ (U i₀))
  have h1_nonneg : 0 ≤ 1 + ε * α i₀ := by
    have habs := hεh_le (x i₀)
    rw [h_on_Ui₀ (x i₀) (hxU i₀)] at habs
    linarith [neg_abs_le (ε * α i₀)]
  rw [ENNReal.toReal_ofReal h1_nonneg] at h_eval
  have hfactor : 1 + ε * α i₀ = 1 := by nlinarith
  exact (mul_ne_zero hε_pos.ne' hα_i₀) (by linarith)

/-- **Winkler's Extreme Point Theorem** (`momentInequalitySet` form): on any Hausdorff topological
space `Ω` whose open sets are measurable, every midpoint-extreme probability measure `μ` of
`momentInequalitySet s g c` has topological support of extended cardinality at most `m + 1`. -/
theorem encard_support_le_of_extreme_momentInequalitySet {Ω : Type*} [TopologicalSpace Ω]
    [T2Space Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {m : ℕ} {s : Set Ω}
    {g : Fin m → Ω → ℝ} {c : Fin m → ℝ} {μ : Measure Ω} (hμ : μ ∈ momentInequalitySet s g c)
    (hextr : ∀ μ₁ ∈ momentInequalitySet s g c, ∀ μ₂ ∈ momentInequalitySet s g c,
      (1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂ = μ → μ₁ = μ) :
    μ.support.encard ≤ (m + 1 : ℕ) := by
  obtain ⟨hprob, hs, hg⟩ := hμ
  let c' : Fin m → ℝ := fun j ↦ ∫ x, g j x ∂μ
  have hμ_eq : μ ∈ momentEqualitySet s g c' := ⟨hprob, hs, fun j ↦ ⟨(hg j).1, rfl⟩⟩
  have hsub : momentEqualitySet s g c' ⊆ momentInequalitySet s g c := fun _ ⟨hprob_ν, hs_ν, hg_ν⟩ ↦
    ⟨hprob_ν, hs_ν, fun j ↦ ⟨(hg_ν j).1, (hg_ν j).2.trans_le (hg j).2⟩⟩
  exact encard_support_le_of_extreme_momentEqualitySet hμ_eq fun μ₁ hμ₁ μ₂ hμ₂ hmid ↦
    hextr μ₁ (hsub hμ₁) μ₂ (hsub hμ₂) hmid

end Winkler

/-! ### Sharpness of `m + 1` and Gaussian continuous-to-discrete witnesses -/

section Witnesses

/-- Any probability measure concentrated on `{-1, 1} ⊆ ℝ` with zero first moment coincides with the
symmetric two-point Dirac mixture `(1 / 2) • δ_{-1} + (1 / 2) • δ_1`. -/
theorem eq_two_point_of_mem_momentEqualitySet_pair {μ : Measure ℝ}
    (hμ : μ ∈ momentEqualitySet ({-1, 1} : Set ℝ) (fun _ : Fin 1 ↦ id) 0) :
    μ = (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
  obtain ⟨hprob, hs, hg⟩ := hμ
  have hrest : μ = μ.restrict ({-1, 1} : Set ℝ) :=
    (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hs)).symm
  have hpair : ({-1, 1} : Set ℝ) = ({-1} : Set ℝ) ∪ ({1} : Set ℝ) := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff, mem_union]
  have hdisj : Disjoint ({-1} : Set ℝ) ({1} : Set ℝ) := disjoint_singleton.mpr (by norm_num)
  have hdecomp : μ = μ {-1} • Measure.dirac (-1 : ℝ) + μ {1} • Measure.dirac (1 : ℝ) := by
    conv_lhs => rw [hrest, hpair]
    rw [Measure.restrict_union hdisj (measurableSet_singleton 1), Measure.restrict_singleton,
      Measure.restrict_singleton]
  have huniv : μ.real {-1} + μ.real {1} = 1 := by
    have hu := congrArg (fun ν : Measure ℝ ↦ (ν univ).toReal) hdecomp
    simp only [measure_univ, ENNReal.toReal_one, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one] at hu
    rw [ENNReal.toReal_add (measure_ne_top μ {-1}) (measure_ne_top μ {1})] at hu
    exact hu.symm
  have hmean : -μ.real {-1} + μ.real {1} = 0 := by
    have hm := (hg 0).2
    simp only [Pi.zero_apply, id_eq] at hm
    rw [hdecomp, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (measure_ne_top μ {-1}))
      ((integrable_dirac (by simp)).smul_measure (measure_ne_top μ {1}))] at hm
    simpa [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def] using hm
  have hr_neg : μ.real {-1} = 1 / 2 := by linarith
  have hr_pos : μ.real {1} = 1 / 2 := by linarith
  have hm_neg : μ {-1} = (1 / 2 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {-1}), ← measureReal_def, hr_neg,
      ENNReal.ofReal_div_of_pos two_pos]
    simp
  have hm_pos : μ {1} = (1 / 2 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {1}), ← measureReal_def, hr_pos,
      ENNReal.ofReal_div_of_pos two_pos]
    simp
  rw [hdecomp, hm_neg, hm_pos]

/-- Sharpness witness at `m = 1`: the symmetric two-point measure `(1 / 2) • δ_{-1} + (1 / 2) • δ_1`
belongs to `momentEqualitySet {-1, 1} (fun _ ↦ id) 0`, is midpoint-extreme, and has support of
extended cardinality `2 = m + 1`. -/
theorem two_point_mem_and_extreme_momentEqualitySet :
    let ρ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    ρ ∈ momentEqualitySet ({-1, 1} : Set ℝ) (fun _ : Fin 1 ↦ id) 0 ∧
      (∀ μ₁ ∈ momentEqualitySet ({-1, 1} : Set ℝ) (fun _ : Fin 1 ↦ id) 0,
        ∀ μ₂ ∈ momentEqualitySet ({-1, 1} : Set ℝ) (fun _ : Fin 1 ↦ id) 0,
        (1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂ = ρ → μ₁ = ρ) ∧
      ρ.support.encard = 2 := by
  intro ρ
  have hρ_eq : ρ = finiteDiracMeasure ![(1 / 2 : ℝ), 1 / 2] ![-1, 1] := by
    ext E hE
    simp [ρ, finiteDiracMeasure, Fin.sum_univ_two, hE]
  have hρ_mem : ρ ∈ momentEqualitySet ({-1, 1} : Set ℝ) (fun _ : Fin 1 ↦ id) 0 := by
    rw [hρ_eq]
    refine ⟨isProbabilityMeasure_finiteDiracMeasure (by intro r; fin_cases r <;> norm_num)
      (by simp [Fin.sum_univ_two]; norm_num) _, ?_,
      fun _ ↦ ⟨integrable_finiteDiracMeasure _ _ _, ?_⟩⟩
    · exact finiteDiracMeasure_compl_eq_zero _ fun r ↦ by fin_cases r <;> simp
    · rw [integral_finiteDiracMeasure (by intro r; fin_cases r <;> norm_num)]
      simp [Fin.sum_univ_two]
  refine ⟨hρ_mem, fun μ₁ hμ₁ _ _ _ ↦ eq_two_point_of_mem_momentEqualitySet_pair hμ₁, ?_⟩
  rw [hρ_eq, support_finiteDiracMeasure_of_pos (by intro r; fin_cases r <;> norm_num)]
  have hrange : Set.range (![-1, 1] : Fin 2 → ℝ) = ({-1, 1} : Set ℝ) := by
    ext x; simp [or_comm]
  rw [hrange]
  exact encard_pair (by norm_num)

/-- Sharpness obstruction at `m = 1`: no measure with support cardinality `≤ 1` belongs to
`momentEqualitySet ({-1, 1} : Set ℝ) (fun _ : Fin 1 ↦ id) 0`. -/
theorem eq_empty_momentEqualitySet_pair_encard_support_le_one :
    {μ ∈ momentEqualitySet ({-1, 1} : Set ℝ) (fun _ : Fin 1 ↦ id) 0 |
      μ.support.encard ≤ 1} = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun μ ⟨hμ, hle⟩ ↦ ?_
  have hμ_eq := eq_two_point_of_mem_momentEqualitySet_pair hμ
  have hcard := two_point_mem_and_extreme_momentEqualitySet.2.2
  rw [hμ_eq] at hle
  rw [hcard] at hle
  exact absurd hle (by decide)

/-- Continuous-to-discrete witness: `gaussianReal 0 1` belongs to
`momentInequalitySet univ ![id, fun x : ℝ ↦ x ^ 2] ![0, 1]` and has full support `univ`. -/
theorem gaussianReal_mem_momentInequalitySet_and_support_univ :
    gaussianReal 0 1 ∈ momentInequalitySet univ ![id, fun x : ℝ ↦ x ^ 2] ![0, 1] ∧
      (gaussianReal 0 1).support = univ := by
  refine ⟨⟨inferInstance, by simp, fun j ↦ ?_⟩, ?_⟩
  · fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact ⟨(memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl, by simp⟩
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨(memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq, ?_⟩
      rw [TauCeti.Probability.integral_sq_gaussianReal]
      norm_num
  · refine Subset.antisymm (subset_univ _) ?_
    calc
      (univ : Set ℝ) = (volume : Measure ℝ).support := Measure.support_eq_univ.symm
      _ ⊆ (gaussianReal 0 1).support :=
        (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)).support_mono

/-- Discretization witness: the finite-support moment inequality set
`{μ ∈ momentInequalitySet univ ![id, fun x : ℝ ↦ x ^ 2] ![0, 1] | μ.support.encard ≤ 3}` is
nonempty. -/
theorem nonempty_momentInequalitySet_gaussian_encard_support_le_three :
    {μ ∈ momentInequalitySet univ ![id, fun x : ℝ ↦ x ^ 2] ![0, 1] |
      μ.support.encard ≤ 3}.Nonempty := by
  have hne : (momentInequalitySet univ ![id, fun x : ℝ ↦ x ^ 2] ![0, 1]).Nonempty :=
    ⟨gaussianReal 0 1, gaussianReal_mem_momentInequalitySet_and_support_univ.1⟩
  simpa using (nonempty_encard_support_le_iff_momentInequalitySet (m := 2)).mpr hne

end Witnesses

end ProbabilityTheory

end
