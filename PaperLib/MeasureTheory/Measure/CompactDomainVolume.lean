/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Continuous Function $L^p$ Embeddings and Induced Lebesgue Measures on Compact Euclidean Domains

This module develops two general measure-theoretic APIs for compact spaces and compact subsets of
Euclidean space, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuous Functions in $L^2(\mu)$ and $L^1(\mu)$**: on any compact Borel topological space
   `X` equipped with a finite measure `μ`, formulas for the squared $L^2$-norm
   `MeasureTheory.ContinuousMap.norm_sq_toLp`, integral characterization of $L^2$-orthonormality
   `MeasureTheory.ContinuousMap.orthonormal_toLp_iff`, non-vanishing measure and nonemptiness from
   a nonempty orthonormal family, and $L^1$-norm and distance formulas
   `MeasureTheory.ContinuousMap.norm_toLp_one` and `MeasureTheory.ContinuousMap.dist_toLp_one`.
2. **Induced Subtype Lebesgue Measure on Compact Euclidean Domains**: finiteness
   `MeasureTheory.isFiniteMeasure_comap_subtype_volume`, set-measure evaluation
   `MeasureTheory.comap_subtype_volume_apply`, Bochner set-integral bridge
   `MeasureTheory.integral_comap_subtype_volume_eq_setIntegral`, `IsOpenPosMeasure` for regular
   compact sets `D ⊆ closure (interior D)` and positive-radius closed balls, together with
   positive and negative Euclidean witnesses.

## Main declarations

* `MeasureTheory.ContinuousMap.norm_sq_toLp`,
  `MeasureTheory.ContinuousMap.orthonormal_toLp_iff`,
  `MeasureTheory.measure_univ_ne_zero_of_orthonormal_toLp`,
  `MeasureTheory.nonempty_of_orthonormal_toLp`,
  `MeasureTheory.ContinuousMap.norm_toLp_one`,
  `MeasureTheory.ContinuousMap.dist_toLp_one`.
* `MeasureTheory.isFiniteMeasure_comap_subtype_volume`,
  `MeasureTheory.comap_subtype_volume_apply`,
  `MeasureTheory.integral_comap_subtype_volume_eq_setIntegral`,
  `MeasureTheory.isOpenPosMeasure_comap_subtype_volume_of_subset_closure_interior`,
  `MeasureTheory.isOpenPosMeasure_comap_subtype_closedBall`,
  `MeasureTheory.not_isOpenPosMeasure_comap_subtype_singleton`,
  `MeasureTheory.exists_nontrivial_compactDomainVolume_witness`.

## References

* Ricardo Carrizo Vergara, *Necessary and sufficient conditions for a family of continuous
  functions to form a Karhunen-Lo\`eve basis*, arXiv:2208.14779 (2022) (source licensed under
  CC0 1.0).
-/

public section
noncomputable section

namespace MeasureTheory

open scoped ENNReal InnerProductSpace

/-! ### 1. Continuous functions in `L²(μ)` and `L¹(μ)` on compact Borel spaces -/

section ContinuousMapLp

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The squared `L²(μ)` norm of an embedded continuous function on a compact finite-measure Borel
space equals the integral of its square. -/
theorem ContinuousMap.norm_sq_toLp (μ : Measure X) [IsFiniteMeasure μ] (g : C(X, ℝ)) :
    ‖ContinuousMap.toLp (E := ℝ) 2 μ ℝ g‖ ^ 2 = ∫ x : X, (g x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [sq]

/-- Integral characterization of `L²(μ)`-orthonormality for a family of continuous real functions on
a compact finite-measure Borel space. -/
theorem ContinuousMap.orthonormal_toLp_iff (μ : Measure X) [IsFiniteMeasure μ] {ι : Type*}
    {f : ι → C(X, ℝ)} :
    Orthonormal ℝ (fun n ↦ ContinuousMap.toLp (E := ℝ) 2 μ ℝ (f n)) ↔
      (∀ n, ∫ x : X, (f n x) ^ 2 ∂μ = 1) ∧
        ∀ n m, n ≠ m → ∫ x : X, f n x * f m x ∂μ = 0 := by
  refine ⟨fun hf ↦ ⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩, fun ⟨hnorm, horth⟩ ↦ ⟨fun n ↦ ?_, ?_⟩⟩
  · rw [← ContinuousMap.norm_sq_toLp μ, hf.1 n, one_pow]
  · have hin : ⟪ContinuousMap.toLp (E := ℝ) 2 μ ℝ (f n),
        ContinuousMap.toLp (E := ℝ) 2 μ ℝ (f m)⟫_ℝ = 0 := hf.2 hnm
    rw [ContinuousMap.inner_toLp] at hin
    simpa [mul_comm] using hin
  · have hsq : ‖ContinuousMap.toLp (E := ℝ) 2 μ ℝ (f n)‖ ^ 2 = 1 ^ 2 := by
      rw [ContinuousMap.norm_sq_toLp μ, hnorm n, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · intro n m hnm
    rw [ContinuousMap.inner_toLp]
    simpa [mul_comm] using horth n m hnm

/-- If `C(X, ℝ)` admits a nonempty orthonormal family in `L²(μ)`, then `μ Set.univ ≠ 0`. -/
theorem measure_univ_ne_zero_of_orthonormal_toLp {ι : Type*} [Nonempty ι] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ι → C(X, ℝ)}
    (hf : Orthonormal ℝ (fun n ↦ ContinuousMap.toLp (E := ℝ) 2 μ ℝ (f n))) :
    μ Set.univ ≠ 0 := by
  intro hzero
  obtain ⟨n₀⟩ := ‹Nonempty ι›
  have h1 := ((ContinuousMap.orthonormal_toLp_iff μ).mp hf).1 n₀
  rw [Measure.measure_univ_eq_zero.mp hzero, integral_zero_measure] at h1
  exact zero_ne_one h1

/-- If `C(X, ℝ)` admits a nonempty orthonormal family in `L²(μ)`, then `X` is nonempty. -/
theorem nonempty_of_orthonormal_toLp {ι : Type*} [Nonempty ι] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ι → C(X, ℝ)}
    (hf : Orthonormal ℝ (fun n ↦ ContinuousMap.toLp (E := ℝ) 2 μ ℝ (f n))) :
    Nonempty X := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  apply measure_univ_ne_zero_of_orthonormal_toLp hf
  have huniv : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty Set.univ
  rw [huniv, measure_empty]

/-- The `L¹(μ)` norm of an embedded continuous function on a compact finite-measure Borel space
equals the integral of its absolute value. -/
theorem ContinuousMap.norm_toLp_one (μ : Measure X) [IsFiniteMeasure μ] (g : C(X, ℝ)) :
    ‖ContinuousMap.toLp (E := ℝ) 1 μ ℝ g‖ = ∫ x : X, |g x| ∂μ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp (p := 1) (μ := μ) (𝕜 := ℝ)] with x hx
  rw [hx, Real.norm_eq_abs]

/-- The `L¹(μ)` distance between two embedded continuous functions on a compact finite-measure
Borel space equals the integral of the absolute value of their difference. -/
theorem ContinuousMap.dist_toLp_one (μ : Measure X) [IsFiniteMeasure μ] (g₁ g₂ : C(X, ℝ)) :
    dist (ContinuousMap.toLp (E := ℝ) 1 μ ℝ g₁) (ContinuousMap.toLp (E := ℝ) 1 μ ℝ g₂) =
      ∫ x : X, |g₁ x - g₂ x| ∂μ := by
  rw [dist_eq_norm, ← map_sub, ContinuousMap.norm_toLp_one]
  rfl

end ContinuousMapLp

/-! ### 2. Subtype Lebesgue measure on compact Euclidean domains -/

section CompactEuclideanDomain

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- For any compact subset `D` of `EuclideanSpace ℝ (Fin d)`, the induced Lebesgue subtype measure
`Measure.comap Subtype.val volume` on `D` is finite. -/
theorem isFiniteMeasure_comap_subtype_volume (hD : IsCompact D) :
    IsFiniteMeasure (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) :=
  ⟨by rw [comap_subtypeVal_apply hD.isClosed.measurableSet, Subtype.coe_image_univ]
      exact hD.measure_lt_top⟩

/-- Evaluation of the induced Lebesgue subtype measure on a compact domain `D ⊆ ℝ^d` on any subset
`s : Set D` as the ambient Lebesgue volume of `Subtype.val '' s`. -/
theorem comap_subtype_volume_apply (hD : IsCompact D) (s : Set D) :
    (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) s =
      volume (Subtype.val '' s) :=
  comap_subtypeVal_apply hD.isClosed.measurableSet volume s

/-- Bridge from Bochner integration against `Measure.comap Subtype.val volume` on a compact subset
`D ⊆ ℝ^d` to the ambient set integral `∫ x in D, g' x`. -/
theorem integral_comap_subtype_volume_eq_setIntegral (hD : IsCompact D) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : D → E} {g' : EuclideanSpace ℝ (Fin d) → E}
    (hg : ∀ x : D, g x = g' x) :
    ∫ x : D, g x ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) =
      ∫ x in D, g' x := by
  simp_rw [hg]
  exact integral_subtype_comap hD.isClosed.measurableSet g'

/-- If a compact subset `D ⊆ ℝ^d` satisfies `D ⊆ closure (interior D)`, then the induced Lebesgue
subtype measure on `D` assigns strictly positive measure to every nonempty open subset of `D`. -/
theorem isOpenPosMeasure_comap_subtype_volume_of_subset_closure_interior (hD : IsCompact D)
    (hD_int : D ⊆ closure (interior D)) :
    (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x₀, hx₀⟩ ↦ ?_⟩
  rw [comap_subtype_volume_apply hD]
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
  have hne : (V ∩ interior D).Nonempty :=
    mem_closure_iff.mp (hD_int x₀.property) V hV_open hx₀
  refine (((hV_open.inter isOpen_interior).measure_pos volume hne).trans_le (measure_mono ?_)).ne'
  rintro y ⟨hyV, hy_int⟩
  exact ⟨⟨y, interior_subset hy_int⟩, hyV, rfl⟩

/-- Every Euclidean closed ball `Metric.closedBall c r` of strictly positive radius `0 < r` carries
an open-positive induced Lebesgue subtype measure. -/
theorem isOpenPosMeasure_comap_subtype_closedBall (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) :
    (Measure.comap
      (Subtype.val : Metric.closedBall c r → EuclideanSpace ℝ (Fin d)) volume).IsOpenPosMeasure :=
  isOpenPosMeasure_comap_subtype_volume_of_subset_closure_interior (isCompact_closedBall c r) <|
    calc Metric.closedBall c r
        = closure (Metric.ball c r) := (closure_ball c hr.ne').symm
      _ ⊆ closure (interior (Metric.closedBall c r)) :=
          closure_mono (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)

/-- On any positive-dimensional Euclidean space (`0 < d`), the induced Lebesgue subtype measure on a
singleton `{c}` does not satisfy `IsOpenPosMeasure`, because `Set.univ` is nonempty and open while
having zero Lebesgue volume. -/
theorem not_isOpenPosMeasure_comap_subtype_singleton [NeZero d]
    (c : EuclideanSpace ℝ (Fin d)) :
    ¬ (Measure.comap
      (Subtype.val : ({c} : Set (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
      volume).IsOpenPosMeasure := by
  intro hpos
  have hne : (Measure.comap
      (Subtype.val : ({c} : Set (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
      volume) Set.univ ≠ 0 :=
    hpos.open_pos Set.univ isOpen_univ ⟨⟨c, Set.mem_singleton c⟩, Set.mem_univ _⟩
  rw [comap_subtype_volume_apply isCompact_singleton, Subtype.coe_image_univ,
    measure_singleton] at hne
  exact hne rfl

/-- Positive witness: on `EuclideanSpace ℝ (Fin 1)`, the unit closed ball `Metric.closedBall 0 1`
carries a finite, open-positive induced Lebesgue subtype measure with positive total mass and an
injective `L²`-embedding of continuous functions. -/
theorem exists_nontrivial_compactDomainVolume_witness :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (hD : IsCompact D),
      let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
      let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin 1)) volume
      let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
      μ.IsOpenPosMeasure ∧ 0 < μ Set.univ ∧
        Function.Injective (ContinuousMap.toLp (E := ℝ) 2 μ ℝ) := by
  let D : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hD : IsCompact D := isCompact_closedBall 0 1
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin 1)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
  have hpos : μ.IsOpenPosMeasure := isOpenPosMeasure_comap_subtype_closedBall 0 zero_lt_one
  have huniv : 0 < μ Set.univ := by
    have hne : μ Set.univ ≠ 0 :=
      hpos.open_pos Set.univ isOpen_univ ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩,
        Set.mem_univ _⟩
    exact pos_iff_ne_zero.mpr hne
  exact ⟨D, hD, hpos, huniv, ContinuousMap.toLp_injective (p := 2) (E := ℝ) (𝕜 := ℝ) μ⟩

end CompactEuclideanDomain

end MeasureTheory
