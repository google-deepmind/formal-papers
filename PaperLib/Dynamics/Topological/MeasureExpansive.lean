/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PaperLib.Dynamics.Circle.ExpandingMap
public import PaperLib.Dynamics.Topological.GluingOrbit

/-!
# Positively Measure-Expansive Maps and Equicontinuity Obstructions

This module develops positive measure-expansivity (the measure-theoretic counterpart of positive
expansivity via nullity of forward local stable sets) for arbitrary self-maps on pseudometric
measure spaces, proves that positive measure-expansivity forces atomlessness and follows from
metric positive expansivity on atomless measures, establishes a general Lindelöf equicontinuity
obstruction, and provides concrete positive and negative witnesses on Dirac measures, identity
maps, and expanding circle multiplication maps. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Dynamics.IsPositivelyExpansiveMeasureWith`: positive measure-expansivity of `f : X → X`
  with respect to `μ : Measure X` at constant `c > 0` (`μ (forwardLocalStableSet f c x) = 0` for
  all `x : X`).
- `PaperLib.Dynamics.IsPositivelyExpansiveMeasure`: existential positive measure-expansivity of
  `f : X → X` with respect to `μ : Measure X`.

## Main results

- `PaperLib.Dynamics.IsPositivelyExpansiveMeasureWith.pos`,
  `PaperLib.Dynamics.IsPositivelyExpansiveMeasureWith.measure_forwardLocalStableSet_eq_zero`,
  `PaperLib.Dynamics.IsPositivelyExpansiveMeasureWith.mono`,
  `PaperLib.Dynamics.IsPositivelyExpansiveMeasureWith.of_absolutelyContinuous`,
  `PaperLib.Dynamics.IsPositivelyExpansiveMeasure.of_absolutelyContinuous`: positivity,
  monotonicity in `c`, and persistence under absolute continuity.
- `PaperLib.Dynamics.IsPositivelyExpansiveMeasureWith.noAtoms`,
  `PaperLib.Dynamics.IsPositivelyExpansiveMeasure.noAtoms`: every positively measure-expansive
  measure has null singletons (`NullSingletonClass μ`).
- `PaperLib.Dynamics.IsPositivelyExpansiveWith.forwardLocalStableSet_eq_singleton`,
  `PaperLib.Dynamics.IsPositivelyExpansiveWith.isPositivelyExpansiveMeasureWith`,
  `PaperLib.Dynamics.IsPositivelyExpansive.isPositivelyExpansiveMeasure`: every positively
  expansive map is positively measure-expansive with respect to every `NullSingletonClass` measure.
- `PaperLib.Dynamics.not_isPositivelyExpansiveMeasure_of_equicontinuousAt_of_lindelofSpace`,
  `PaperLib.Dynamics.not_isPositivelyExpansiveMeasure_of_equicontinuousAt_prob`: on a Lindelöf
  pseudometric space with a nonzero measure (in particular any probability measure), pointwise
  equicontinuity of forward iterates precludes positive measure-expansivity.
- `PaperLib.Dynamics.not_isPositivelyExpansiveMeasure_dirac`,
  `PaperLib.Dynamics.not_isPositivelyExpansiveMeasure_id`,
  `PaperLib.Dynamics.isPositivelyExpansiveMeasure_circleMulMap`,
  `PaperLib.Dynamics.not_isPositivelyExpansiveMeasure_id_unitAddCircle`: concrete positive and
  negative witnesses for Dirac measures, identity maps, and `Dynamics.circleMulMap` on
  `UnitAddCircle`.

## References

- Keonhee Lee and Carlos Arnoldo Morales, *Topological stability and pseudo-orbit tracing property
  for expansive measures*, J. Differential Equations **262** (2017), no. 6, 3467–3487,
  `doi:10.1016/j.jde.2016.04.029`.
- Dante Carrasco-Olivera and Carlos Arnoldo Morales, *Expansive measures for flows*,
  J. Differential Equations **256** (2014), no. 7, 2246–2260, `doi:10.1016/j.jde.2013.12.019`.
- Peter Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer-Verlag, New York, 1982, `doi:10.1007/978-1-4612-5775-2`.
- Nobuo Aoki and Koichi Hiraide, *Topological Theory of Dynamical Systems: Recent Advances*,
  North-Holland Mathematical Library **52**, North-Holland, Amsterdam, 1994.
* C. A. Morales, *A measure-theoretic expansion exponent*, arXiv:2504.16456 (2025) (source
  licensed under CC BY 4.0).

## Tags

positive measure-expansivity, forward local stable set, equicontinuity, atomless measure,
circle endomorphism
-/

public section

open MeasureTheory
open _root_.Dynamics (IsPositivelyExpansive IsPositivelyExpansiveWith circleMulMap
  forwardLocalStableSet forwardLocalStableSet_mono isPositivelyExpansive_circleMulMap
  self_mem_forwardLocalStableSet)

namespace PaperLib.Dynamics

/-! ### 1. Positive measure-expansivity definitions and basic properties -/

section PositivelyExpansiveMeasureDefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Positive measure-expansivity of `f : X → X` with respect to `μ : Measure X` at constant
`c : ℝ`: `0 < c` and every forward local stable set `forwardLocalStableSet f c x` has
`μ`-measure `0`. -/
@[expose] def IsPositivelyExpansiveMeasureWith (c : ℝ) (f : X → X) (μ : Measure X) : Prop :=
  0 < c ∧ ∀ x : X, μ (forwardLocalStableSet f c x) = 0

/-- Definitional unfolding of `PaperLib.Dynamics.IsPositivelyExpansiveMeasureWith`. -/
lemma isPositivelyExpansiveMeasureWith_def (c : ℝ) (f : X → X) (μ : Measure X) :
    IsPositivelyExpansiveMeasureWith c f μ =
      (0 < c ∧ ∀ x : X, μ (forwardLocalStableSet f c x) = 0) := rfl

/-- Characterization of `PaperLib.Dynamics.IsPositivelyExpansiveMeasureWith`. -/
@[grind =]
lemma isPositivelyExpansiveMeasureWith_iff {c : ℝ} {f : X → X} {μ : Measure X} :
    IsPositivelyExpansiveMeasureWith c f μ ↔
      0 < c ∧ ∀ x : X, μ (forwardLocalStableSet f c x) = 0 := Iff.rfl

/-- Positive measure-expansivity of `f : X → X` with respect to `μ : Measure X`: existence of a
constant `c > 0` satisfying `IsPositivelyExpansiveMeasureWith c f μ`. -/
@[expose] def IsPositivelyExpansiveMeasure (f : X → X) (μ : Measure X) : Prop :=
  ∃ c : ℝ, IsPositivelyExpansiveMeasureWith c f μ

/-- Definitional unfolding of `PaperLib.Dynamics.IsPositivelyExpansiveMeasure`. -/
lemma isPositivelyExpansiveMeasure_def (f : X → X) (μ : Measure X) :
    IsPositivelyExpansiveMeasure f μ = ∃ c : ℝ, IsPositivelyExpansiveMeasureWith c f μ := rfl

/-- Characterization of `PaperLib.Dynamics.IsPositivelyExpansiveMeasure`. -/
@[grind =]
lemma isPositivelyExpansiveMeasure_iff {f : X → X} {μ : Measure X} :
    IsPositivelyExpansiveMeasure f μ ↔ ∃ c : ℝ, IsPositivelyExpansiveMeasureWith c f μ := Iff.rfl

/-- The expansivity constant of `PaperLib.Dynamics.IsPositivelyExpansiveMeasureWith` is strictly
positive. -/
theorem IsPositivelyExpansiveMeasureWith.pos {c : ℝ} {f : X → X} {μ : Measure X}
    (h : IsPositivelyExpansiveMeasureWith c f μ) : 0 < c := h.1

/-- Under `PaperLib.Dynamics.IsPositivelyExpansiveMeasureWith c f μ`, every forward local stable
set `forwardLocalStableSet f c x` has `μ`-measure zero. -/
theorem IsPositivelyExpansiveMeasureWith.measure_forwardLocalStableSet_eq_zero {c : ℝ}
    {f : X → X} {μ : Measure X} (h : IsPositivelyExpansiveMeasureWith c f μ) (x : X) :
    μ (forwardLocalStableSet f c x) = 0 := h.2 x

/-- `PaperLib.Dynamics.IsPositivelyExpansiveMeasureWith c f μ` implies
`PaperLib.Dynamics.IsPositivelyExpansiveMeasure f μ`. -/
theorem IsPositivelyExpansiveMeasureWith.isPositivelyExpansiveMeasure {c : ℝ} {f : X → X}
    {μ : Measure X} (h : IsPositivelyExpansiveMeasureWith c f μ) :
    IsPositivelyExpansiveMeasure f μ := ⟨c, h⟩

/-- Decreasing a positive expansivity constant preserves
`PaperLib.Dynamics.IsPositivelyExpansiveMeasureWith`. -/
theorem IsPositivelyExpansiveMeasureWith.mono {c₁ c₂ : ℝ} {f : X → X} {μ : Measure X}
    (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) (h : IsPositivelyExpansiveMeasureWith c₂ f μ) :
    IsPositivelyExpansiveMeasureWith c₁ f μ :=
  ⟨hc₁, fun x ↦
    measure_mono_null (forwardLocalStableSet_mono hle x)
      (h.measure_forwardLocalStableSet_eq_zero x)⟩

/-- If `f` is positively measure-expansive with respect to `μ` at constant `c`, then `μ` assigns
zero measure to every singleton `{x}`. -/
theorem IsPositivelyExpansiveMeasureWith.measure_singleton_eq_zero {c : ℝ} {f : X → X}
    {μ : Measure X} (h : IsPositivelyExpansiveMeasureWith c f μ) (x : X) : μ {x} = 0 :=
  measure_mono_null
    (Set.singleton_subset_iff.mpr (self_mem_forwardLocalStableSet h.pos.le x))
    (h.measure_forwardLocalStableSet_eq_zero x)

/-- If `f` is positively measure-expansive with respect to `μ` at constant `c`, then `μ` assigns
zero measure to every singleton (`NullSingletonClass μ`). -/
theorem IsPositivelyExpansiveMeasureWith.noAtoms {c : ℝ} {f : X → X} {μ : Measure X}
    (h : IsPositivelyExpansiveMeasureWith c f μ) : NullSingletonClass μ :=
  ⟨h.measure_singleton_eq_zero⟩

/-- If `f` is positively measure-expansive with respect to `μ`, then `μ` assigns zero measure to
every singleton (`NullSingletonClass μ`). -/
theorem IsPositivelyExpansiveMeasure.noAtoms {f : X → X} {μ : Measure X}
    (h : IsPositivelyExpansiveMeasure f μ) : NullSingletonClass μ :=
  let ⟨_, hc⟩ := h; hc.noAtoms

/-- Positive measure-expansivity with constant `c` passes downward along absolute continuity
`μ₁ ≪ μ₂`. -/
theorem IsPositivelyExpansiveMeasureWith.of_absolutelyContinuous {c : ℝ} {f : X → X}
    {μ₁ μ₂ : Measure X} (hμ : μ₁ ≪ μ₂) (h : IsPositivelyExpansiveMeasureWith c f μ₂) :
    IsPositivelyExpansiveMeasureWith c f μ₁ :=
  ⟨h.pos, fun x ↦ hμ (h.measure_forwardLocalStableSet_eq_zero x)⟩

/-- Positive measure-expansivity passes downward along absolute continuity `μ₁ ≪ μ₂`. -/
theorem IsPositivelyExpansiveMeasure.of_absolutelyContinuous {f : X → X} {μ₁ μ₂ : Measure X}
    (hμ : μ₁ ≪ μ₂) (h : IsPositivelyExpansiveMeasure f μ₂) :
    IsPositivelyExpansiveMeasure f μ₁ :=
  let ⟨c, hc⟩ := h; ⟨c, hc.of_absolutelyContinuous hμ⟩

end PositivelyExpansiveMeasureDefs

section MetricBridge

/-- Under `Dynamics.IsPositivelyExpansiveWith c f`, every forward local stable set of radius `c`
is the singleton `{x}`. -/
theorem IsPositivelyExpansiveWith.forwardLocalStableSet_eq_singleton {X : Type*}
    [PseudoMetricSpace X] {c : ℝ} {f : X → X} (h : IsPositivelyExpansiveWith c f) (x : X) :
    forwardLocalStableSet f c x = {x} :=
  Set.Subset.antisymm (fun _ hy ↦ h.2 fun n ↦ hy n)
    (Set.singleton_subset_iff.mpr (self_mem_forwardLocalStableSet h.1.le x))

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Every positively expansive map with constant `c` is positively measure-expansive with the same
constant `c` with respect to every `NullSingletonClass` measure. -/
theorem IsPositivelyExpansiveWith.isPositivelyExpansiveMeasureWith {c : ℝ} {f : X → X}
    {μ : Measure X} [NullSingletonClass μ] (h : IsPositivelyExpansiveWith c f) :
    IsPositivelyExpansiveMeasureWith c f μ :=
  ⟨h.1, fun x ↦ by
    rw [IsPositivelyExpansiveWith.forwardLocalStableSet_eq_singleton h x, measure_singleton]⟩

/-- Every positively expansive map is positively measure-expansive with respect to every
`NullSingletonClass` measure. -/
theorem IsPositivelyExpansive.isPositivelyExpansiveMeasure {f : X → X} {μ : Measure X}
    [NullSingletonClass μ] (h : IsPositivelyExpansive f) :
    IsPositivelyExpansiveMeasure f μ :=
  let ⟨c, hc⟩ := h; ⟨c, IsPositivelyExpansiveWith.isPositivelyExpansiveMeasureWith hc⟩

end MetricBridge

/-! ### 2. Lindelöf equicontinuity obstruction -/

section EquicontinuityObstruction

/-- On a Lindelöf pseudometric space `X` equipped with a nonzero measure `μ`, if the forward
iterates `n ↦ f^[n]` are equicontinuous at every point `x : X`, then `f` is not positively
measure-expansive with respect to `μ`. -/
theorem not_isPositivelyExpansiveMeasure_of_equicontinuousAt_of_lindelofSpace
    {X : Type*} [PseudoMetricSpace X] [LindelofSpace X] [MeasurableSpace X]
    {f : X → X} {μ : Measure X} (hμ : μ ≠ 0)
    (heq : ∀ x : X, EquicontinuousAt (fun n : ℕ ↦ f^[n]) x) :
    ¬ IsPositivelyExpansiveMeasure f μ := by
  rintro ⟨c, hc, hnull⟩
  choose δ hδ_pos hδ_ball using fun x : X ↦ Metric.equicontinuousAt_iff.mp (heq x) c hc
  have hball_sub : ∀ x : X, Metric.ball x (δ x) ⊆ forwardLocalStableSet f c x :=
    fun x y hy n ↦ by
      rw [dist_comm]
      exact (hδ_ball x y (Metric.mem_ball.mp hy) n).le
  obtain ⟨r, hr_count, hr_cov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x : X ↦ Metric.ball x (δ x)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hδ_pos x)⟩)
  have huniv_zero : μ Set.univ = 0 :=
    measure_mono_null hr_cov <|
      (measure_biUnion_null_iff hr_count).mpr fun x _ ↦
        measure_mono_null (hball_sub x) (hnull x)
  exact hμ (Measure.measure_univ_eq_zero.mp huniv_zero)

/-- On a Lindelöf pseudometric space `X` equipped with a probability measure `μ`, if the forward
iterates `n ↦ f^[n]` are equicontinuous at every point `x : X`, then `f` is not positively
measure-expansive with respect to `μ`. -/
theorem not_isPositivelyExpansiveMeasure_of_equicontinuousAt_prob
    {X : Type*} [PseudoMetricSpace X] [LindelofSpace X] [MeasurableSpace X]
    {f : X → X} (μ : Measure X) [IsProbabilityMeasure μ]
    (heq : ∀ x : X, EquicontinuousAt (fun n : ℕ ↦ f^[n]) x) :
    ¬ IsPositivelyExpansiveMeasure f μ :=
  not_isPositivelyExpansiveMeasure_of_equicontinuousAt_of_lindelofSpace
    (IsProbabilityMeasure.ne_zero μ) heq

end EquicontinuityObstruction

/-! ### 3. Concrete positive and negative witnesses -/

section ConcreteWitnesses

/-- No self-map `f : X → X` is positively measure-expansive with respect to a Dirac point mass
`Measure.dirac x`. -/
theorem not_isPositivelyExpansiveMeasure_dirac {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (f : X → X) (x : X) :
    ¬ IsPositivelyExpansiveMeasure f (Measure.dirac x) := by
  intro h
  have h0 : Measure.dirac x {x} = 0 := h.noAtoms.measure_singleton x
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton x)] at h0
  exact one_ne_zero h0

/-- On any Lindelöf pseudometric space with a nonzero measure `μ`, the identity map `id` is not
positively measure-expansive with respect to `μ`. -/
theorem not_isPositivelyExpansiveMeasure_id {X : Type*} [PseudoMetricSpace X] [LindelofSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : μ ≠ 0) :
    ¬ IsPositivelyExpansiveMeasure (id : X → X) μ :=
  not_isPositivelyExpansiveMeasure_of_equicontinuousAt_of_lindelofSpace hμ fun _ ↦
    Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun _ hy _ ↦ by
      simpa only [Function.iterate_id, id_eq, dist_comm] using hy⟩

/-- For every integer `q ≥ 2`, the expanding circle multiplication map `circleMulMap q` is
positively measure-expansive with respect to Haar measure `volume` on `UnitAddCircle`. -/
theorem isPositivelyExpansiveMeasure_circleMulMap {q : ℕ} (hq : 2 ≤ q) :
    IsPositivelyExpansiveMeasure (circleMulMap q) volume :=
  IsPositivelyExpansive.isPositivelyExpansiveMeasure (isPositivelyExpansive_circleMulMap hq)

/-- The identity map on `UnitAddCircle` is not positively measure-expansive with respect to Haar
measure `volume`. -/
theorem not_isPositivelyExpansiveMeasure_id_unitAddCircle :
    ¬ IsPositivelyExpansiveMeasure (id : UnitAddCircle → UnitAddCircle) volume := by
  refine not_isPositivelyExpansiveMeasure_id ?_
  rw [ne_eq, ← Measure.measure_univ_eq_zero, UnitAddCircle.measure_univ]
  exact one_ne_zero

end ConcreteWitnesses

end PaperLib.Dynamics
