module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.MetricSpace.Polish.OpenEmbedding

import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Polish Locally Compact Spaces and Borel Cross-Sections of Open Surjections

This module establishes the Polish and standard Borel structure of second-countable locally compact
Hausdorff topological spaces via `TauCeti.Topology.MetricSpace.Polish.LocallyCompact` (and
re-exports `Topology.IsOpenEmbedding.polishSpace` from
`TauCeti.Topology.MetricSpace.Polish.OpenEmbedding`), and proves the existence of global Borel
cross-sections (measurable right inverses) for continuous open surjections from Polish Borel spaces
(and second-countable locally compact Hausdorff Borel spaces) onto $T_1$ spaces with measurable open
sets via `TauCeti.MeasureTheory.MeasurableSpace.Selection` (and
`PaperLib.MeasureTheory.Constructions.MeasurableSelection`).

## Main declarations

- `OnePoint.secondCountableTopology`,
  `TopologicalSpace.polishSpace_of_locallyCompact_secondCountable`: second-countability of the
  Alexandroff one-point compactification and the `PolishSpace` instance (hence automatic
  `StandardBorelSpace` instance) for second-countable locally compact Hausdorff spaces.
- `MeasureTheory.IsBorelRightInverse`, `MeasureTheory.isBorelRightInverse_def`,
  `MeasureTheory.isBorelRightInverse_iff`: predicate asserting that $c : Y \to X$ is measurable and
  satisfies $q(c(y)) = y$ for every $y \in Y$.
- `MeasureTheory.exists_isBorelRightInverse_of_isOpenMap`,
  `MeasureTheory.borelRightInverseOfIsOpenMap`: existence and extracted measurable selectors of
  Borel cross-sections for continuous open surjections.
- `MeasureTheory.isBorelRightInverse_prodMk_zero_fst`,
  `MeasureTheory.not_isBorelRightInverse_const_zero_fst`: positive and negative witnesses for Borel
  right inverses of $\pi_1 : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$.
-/

@[expose] public section

section PolishLocallyCompact

namespace OnePoint

/-- The Alexandroff one-point compactification $X^*$ of a second-countable locally compact
Hausdorff space $X$ is second-countable. -/
instance secondCountableTopology (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] :
    SecondCountableTopology (OnePoint X) :=
  instSecondCountableTopology

end OnePoint

namespace TopologicalSpace

/-- Every second-countable locally compact Hausdorff topological space is a Polish space
(separable and completely metrizable). -/
instance (priority := 100) polishSpace_of_locallyCompact_secondCountable
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : PolishSpace X :=
  TauCeti.polishSpace_of_weaklyLocallyCompactSpace X

end TopologicalSpace

/-- The Euclidean line $\mathbb{R}$ is a nontrivial second-countable locally compact Hausdorff
Polish space whose Borel $\sigma$-field makes it a standard Borel space. -/
lemma TopologicalSpace.exists_nontrivial_locallyCompact_secondCountable_polishSpace_real :
    Nontrivial ℝ ∧ LocallyCompactSpace ℝ ∧ T2Space ℝ ∧ SecondCountableTopology ℝ ∧
      PolishSpace ℝ ∧ StandardBorelSpace ℝ :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end PolishLocallyCompact

section BorelRightInverse

open Set

namespace MeasureTheory

section Defs

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Given measurable spaces $X$ and $Y$ and maps $q : X \to Y$ and $c : Y \to X$, the map $c$ is a
*Borel right inverse* (or *Borel cross-section*) of $q$ if $c$ is measurable and $q(c(y)) = y$ for
every $y \in Y$. -/
def IsBorelRightInverse (q : X → Y) (c : Y → X) : Prop :=
  Measurable c ∧ Function.RightInverse c q

/-- Definitional unfolding of `MeasureTheory.IsBorelRightInverse`. -/
lemma isBorelRightInverse_def (q : X → Y) (c : Y → X) :
    IsBorelRightInverse q c = (Measurable c ∧ Function.RightInverse c q) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.IsBorelRightInverse`. -/
@[simp, grind =]
lemma isBorelRightInverse_iff {q : X → Y} {c : Y → X} :
    IsBorelRightInverse q c ↔ Measurable c ∧ ∀ y, q (c y) = y :=
  Iff.rfl

/-- A Borel right inverse $c : Y \to X$ is measurable. -/
lemma IsBorelRightInverse.measurable {q : X → Y} {c : Y → X}
    (hc : IsBorelRightInverse q c) : Measurable c :=
  hc.1

/-- A Borel right inverse $c : Y \to X$ of $q : X \to Y$ is a set-theoretic right inverse of $q$. -/
lemma IsBorelRightInverse.rightInverse {q : X → Y} {c : Y → X}
    (hc : IsBorelRightInverse q c) : Function.RightInverse c q :=
  hc.2

/-- Evaluating $q$ after a Borel right inverse $c$ of $q$ recovers $y$ at every $y \in Y$. -/
lemma IsBorelRightInverse.apply_eq {q : X → Y} {c : Y → X}
    (hc : IsBorelRightInverse q c) (y : Y) : q (c y) = y :=
  hc.2 y

end Defs

section OpenSurjection

/-- For an open map $q : X \to Y$ into a topological space $Y$ whose open subsets are measurable,
the fiber multifunction $y \mapsto q^{-1}(\{y\})$ is Effros measurable. -/
lemma isEffrosMeasurable_preimage_singleton_of_isOpenMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {q : X → Y}
    (hq_open : IsOpenMap q) :
    IsEffrosMeasurable (fun y : Y ↦ q ⁻¹' {y}) := by
  rw [isEffrosMeasurable_iff]
  intro U hU
  have h_eq : SetValuedMap.preimage (fun y : Y ↦ q ⁻¹' {y}) U = q '' U := by
    ext y
    simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, mem_inter_iff, mem_preimage,
      mem_singleton_iff, mem_image]
    exact ⟨fun ⟨x, hqx, hxU⟩ ↦ ⟨x, hxU, hqx⟩, fun ⟨x, hxU, hqx⟩ ↦ ⟨x, hqx, hxU⟩⟩
  rw [h_eq]
  exact (hq_open U hU).measurableSet

section PolishDomain

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T1Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- **Borel cross-sections for continuous open surjections**: let $X$ be a Polish space equipped
with its Borel $\sigma$-field, let $Y$ be a $T_1$ topological space equipped with a $\sigma$-field
containing all open sets, and let $q : X \to Y$ be a continuous, open, surjective map. Then $q$
admits a Borel right inverse $c : Y \to X$. -/
theorem exists_isBorelRightInverse_of_isOpenMap {q : X → Y} (hq_cont : Continuous q)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q) :
    ∃ c : Y → X, IsBorelRightInverse q c :=
  IsOpenQuotientMap.exists_measurable_rightInverse
    { surjective := hq_surj, continuous := hq_cont, isOpenMap := hq_open }

/-- Given a continuous open surjection $q : X \to Y$ from a Polish Borel space $X$ onto a $T_1$
space $Y$ with measurable open sets, `MeasureTheory.borelRightInverseOfIsOpenMap` extracts a Borel
right inverse $c : Y \to X$ of $q$. -/
noncomputable def borelRightInverseOfIsOpenMap {q : X → Y} (hq_cont : Continuous q)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q) : Y → X :=
  (exists_isBorelRightInverse_of_isOpenMap hq_cont hq_open hq_surj).choose

/-- Definitional unfolding of `MeasureTheory.borelRightInverseOfIsOpenMap`. -/
lemma borelRightInverseOfIsOpenMap_def {q : X → Y} (hq_cont : Continuous q)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q) :
    borelRightInverseOfIsOpenMap hq_cont hq_open hq_surj =
      (exists_isBorelRightInverse_of_isOpenMap hq_cont hq_open hq_surj).choose :=
  rfl

/-- The extracted selector `MeasureTheory.borelRightInverseOfIsOpenMap` is a Borel right inverse of
$q$. -/
lemma isBorelRightInverse_borelRightInverseOfIsOpenMap {q : X → Y} (hq_cont : Continuous q)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q) :
    IsBorelRightInverse q (borelRightInverseOfIsOpenMap hq_cont hq_open hq_surj) :=
  (exists_isBorelRightInverse_of_isOpenMap hq_cont hq_open hq_surj).choose_spec

/-- The extracted selector `MeasureTheory.borelRightInverseOfIsOpenMap` is measurable. -/
lemma measurable_borelRightInverseOfIsOpenMap {q : X → Y} (hq_cont : Continuous q)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q) :
    Measurable (borelRightInverseOfIsOpenMap hq_cont hq_open hq_surj) :=
  (isBorelRightInverse_borelRightInverseOfIsOpenMap hq_cont hq_open hq_surj).measurable

/-- Evaluating $q$ on `MeasureTheory.borelRightInverseOfIsOpenMap` at $y$ yields $y$. -/
lemma borelRightInverseOfIsOpenMap_apply {q : X → Y} (hq_cont : Continuous q)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q) (y : Y) :
    q (borelRightInverseOfIsOpenMap hq_cont hq_open hq_surj y) = y :=
  (isBorelRightInverse_borelRightInverseOfIsOpenMap hq_cont hq_open hq_surj).apply_eq y

end PolishDomain

section Examples

/-- For the first coordinate projection $\pi_1 : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, the
horizontal embedding $y \mapsto (y, 0)$ is a Borel right inverse of $\pi_1$. -/
lemma isBorelRightInverse_prodMk_zero_fst :
    IsBorelRightInverse (Prod.fst : ℝ × ℝ → ℝ) (fun y : ℝ ↦ (y, (0 : ℝ))) :=
  isBorelRightInverse_iff.mpr ⟨measurable_id.prodMk measurable_const, fun _ ↦ rfl⟩

/-- For the first coordinate projection $\pi_1 : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, the
constant map $y \mapsto (0, 0)$ is not a Borel right inverse of $\pi_1$. -/
lemma not_isBorelRightInverse_const_zero_fst :
    ¬ IsBorelRightInverse (Prod.fst : ℝ × ℝ → ℝ) (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) := by
  rw [isBorelRightInverse_iff]
  rintro ⟨-, h_inv⟩
  exact zero_ne_one (h_inv 1)

end Examples

end OpenSurjection

end MeasureTheory

end BorelRightInverse
