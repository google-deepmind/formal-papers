module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Basic
public import TauCeti.Dynamics.CatMap
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Hausdorff Dimension of Measures and Toral Endomorphisms

This module develops the Hausdorff dimension of measures on extended metric spaces
(`MeasureTheory.measureHausdorffDim`), full-dimension probability measures
(`MeasureTheory.IsFullDimensionMeasure`, `MeasureTheory.IsFullDimensionSpaceMeasure`), Property (P)
constant positive-measure dimension (`MeasureTheory.HasConstantMeasureDim`,
`MeasureTheory.HasConstantPositiveMeasureDim`), and dimension theory on the canonical
$n$-dimensional Euclidean quotient torus `Dynamics.EuclideanTorus` (aliased as
`Dynamics.FlatTorus`): normalized Haar probability measure (`Dynamics.flatTorusHaarMeasure`) of full
Hausdorff dimension $n$ and its measure-preserving bridge to
`volume : Measure (UnitAddTorus (Fin n))`
(`Dynamics.measurePreserving_flatTorusContinuousAddEquivUnitAddTorus`), Hausdorff dimension
preservation under the quotient projection, and nonsingular integer toral endomorphisms
(`Dynamics.toralEndomorphism`), including the specialization to Arnold's cat map
(`TauCeti.catMap`).

## Main declarations

- `MeasureTheory.measureHausdorffDim`, `MeasureTheory.IsFullDimensionMeasure`,
  `MeasureTheory.IsFullDimensionSpaceMeasure`, `MeasureTheory.HasConstantMeasureDim`,
  `MeasureTheory.HasConstantPositiveMeasureDim`: Hausdorff dimension of a measure, full-dimension
  probability measures on subsets and on the ambient space, constant dimension on positive-measure
  subsets, and Property (P).
- `MeasureTheory.measureHausdorffDim_le_dimH_support`,
  `MeasureTheory.measureHausdorffDim_eq_dimH_of_hasConstantPositiveMeasureDim`,
  `MeasureTheory.isFullDimensionMeasure_of_hasConstantPositiveMeasureDim`,
  `MeasureTheory.isFullDimensionSpaceMeasure_of_hasConstantPositiveMeasureDim`: topological support
  upper bound and Property (P) characterizations of full-dimension probability measures.
- `Dynamics.intCastVec`, `Dynamics.intLatticeSubgroup`, `Dynamics.FlatTorus`,
  `Dynamics.flatTorusQuotient`, `Dynamics.flatTorusAddEquivUnitAddTorus`,
  `Dynamics.flatTorusContinuousAddEquivUnitAddTorus`, `Dynamics.flatTorusHaarMeasure`,
  `Dynamics.measurePreserving_flatTorusContinuousAddEquivUnitAddTorus`: canonical torus aliases
  onto `Dynamics.EuclideanTorus`, normalized Haar probability measure, and measure-preserving
  bridge to product Haar `volume`.
- `Dynamics.dimH_image_flatTorusQuotient`, `Dynamics.dimH_preimage_flatTorusQuotient`,
  `Dynamics.dimH_flatTorus`, `Dynamics.isFullDimensionSpaceMeasure_flatTorusHaarMeasure`,
  `Dynamics.measureHausdorffDim_flatTorusHaarMeasure`: Hausdorff dimension preservation under the
  flat torus quotient projection and full Hausdorff dimension $n$ of normalized Haar measure.
- `Dynamics.matrixRealLin`, `Dynamics.toralEndomorphism`, `Dynamics.matrixRealEquiv`,
  `Dynamics.toralEndomorphism_surjective`, `Dynamics.dimH_preimage_toralEndomorphism`,
  `Dynamics.toralEndomorphism_catMap_surjective`,
  `Dynamics.dimH_preimage_toralEndomorphism_catMap`: integer matrix toral endomorphisms,
  surjectivity and preimage Hausdorff dimension preservation for nonsingular integer matrices, and
  specialization to `TauCeti.catMap`.
-/

public section

section MeasureHausdorffDimension

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X]

/-- The Hausdorff dimension of a measure $\mu$ on an extended metric measurable space $X$, defined
as $\inf\{\dim_H(B) \mid B \subseteq X \text{ measurable},\; \mu(B) = 1\}$ in $[0, \infty]$. -/
@[expose] noncomputable def measureHausdorffDim (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (B : Set X) (_ : MeasurableSet B) (_ : μ B = 1), dimH B

/-- Definitional expansion of `MeasureTheory.measureHausdorffDim` as an indexed infimum over
measurable sets of measure $1$. -/
theorem measureHausdorffDim_def (μ : Measure X) :
    measureHausdorffDim μ = ⨅ (B : Set X) (_ : MeasurableSet B) (_ : μ B = 1), dimH B := rfl

/-- Equivalent set-infimum formulation of `MeasureTheory.measureHausdorffDim` over the image of
$\{B \subseteq X \mid B \text{ measurable and } \mu(B) = 1\}$ under `dimH`. -/
theorem measureHausdorffDim_eq_sInf (μ : Measure X) :
    measureHausdorffDim μ = sInf (dimH '' {B : Set X | MeasurableSet B ∧ μ B = 1}) := by
  simp only [measureHausdorffDim, sInf_image, mem_ofPred_eq, iInf_and]

/-- Predicate asserting that $\mu$ is a full-dimension probability measure concentrated on $K$,
meaning $\mu$ is a probability measure with $\mu(K^c) = 0$ and $\dim(\mu) = \dim_H(K)$. -/
@[expose] def IsFullDimensionMeasure (μ : Measure X) (K : Set X) : Prop :=
  IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ measureHausdorffDim μ = dimH K

/-- Definitional equality for `MeasureTheory.IsFullDimensionMeasure`. -/
theorem isFullDimensionMeasure_def (μ : Measure X) (K : Set X) :
    IsFullDimensionMeasure μ K =
      (IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ measureHausdorffDim μ = dimH K) := rfl

/-- Characterization of `MeasureTheory.IsFullDimensionMeasure` as a conjunction of probability
normalization, vanishing complement measure, and equality of Hausdorff dimensions. -/
@[grind =] theorem isFullDimensionMeasure_iff {μ : Measure X} {K : Set X} :
    IsFullDimensionMeasure μ K ↔
      IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ measureHausdorffDim μ = dimH K := Iff.rfl

/-- Predicate asserting that $\mu$ is a full-dimension probability measure on the ambient space
$X$, meaning $\mu$ is a probability measure with $\dim(\mu) = \dim_H(X)$. -/
@[expose] def IsFullDimensionSpaceMeasure (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ measureHausdorffDim μ = dimH (Set.univ : Set X)

/-- Definitional equality for `MeasureTheory.IsFullDimensionSpaceMeasure`. -/
theorem isFullDimensionSpaceMeasure_def (μ : Measure X) :
    IsFullDimensionSpaceMeasure μ =
      (IsProbabilityMeasure μ ∧ measureHausdorffDim μ = dimH (Set.univ : Set X)) := rfl

/-- Characterization of `MeasureTheory.IsFullDimensionSpaceMeasure` as probability normalization
together with $\dim(\mu) = \dim_H(X)$. -/
@[grind =] theorem isFullDimensionSpaceMeasure_iff {μ : Measure X} :
    IsFullDimensionSpaceMeasure μ ↔
      IsProbabilityMeasure μ ∧ measureHausdorffDim μ = dimH (Set.univ : Set X) := Iff.rfl

/-- On the full ambient set `Set.univ`, `MeasureTheory.IsFullDimensionMeasure` is equivalent to
`MeasureTheory.IsFullDimensionSpaceMeasure`. -/
@[simp] theorem isFullDimensionMeasure_univ_iff {μ : Measure X} :
    IsFullDimensionMeasure μ (Set.univ : Set X) ↔ IsFullDimensionSpaceMeasure μ := by
  simp [isFullDimensionMeasure_iff, isFullDimensionSpaceMeasure_iff]

/-- Predicate asserting that $\mu$ assigns constant Hausdorff dimension $\delta$ to every
measurable subset $B \subseteq K$ of strictly positive $\mu$-measure. -/
@[expose] def HasConstantMeasureDim (μ : Measure X) (K : Set X) (δ : ℝ≥0∞) : Prop :=
  ∀ B : Set X, MeasurableSet B → B ⊆ K → 0 < μ B → dimH B = δ

/-- Definitional equality for `MeasureTheory.HasConstantMeasureDim`. -/
theorem hasConstantMeasureDim_def (μ : Measure X) (K : Set X) (δ : ℝ≥0∞) :
    HasConstantMeasureDim μ K δ =
      (∀ B : Set X, MeasurableSet B → B ⊆ K → 0 < μ B → dimH B = δ) := rfl

/-- Characterization of `MeasureTheory.HasConstantMeasureDim` by universal quantification over
measurable subsets $B \subseteq K$ with $0 < \mu(B)$. -/
@[simp, grind =] theorem hasConstantMeasureDim_iff {μ : Measure X} {K : Set X} {δ : ℝ≥0∞} :
    HasConstantMeasureDim μ K δ ↔
      ∀ B : Set X, MeasurableSet B → B ⊆ K → 0 < μ B → dimH B = δ := Iff.rfl

/-- Property (P) on $K$: every measurable subset $B \subseteq K$ with $0 < \mu(B)$ has Hausdorff
dimension equal to $\dim_H(K)$. -/
@[expose] def HasConstantPositiveMeasureDim (μ : Measure X) (K : Set X) : Prop :=
  HasConstantMeasureDim μ K (dimH K)

/-- Definitional equality for `MeasureTheory.HasConstantPositiveMeasureDim`. -/
theorem hasConstantPositiveMeasureDim_def (μ : Measure X) (K : Set X) :
    HasConstantPositiveMeasureDim μ K = HasConstantMeasureDim μ K (dimH K) := rfl

/-- Characterization of Property (P) (`MeasureTheory.HasConstantPositiveMeasureDim`) by universal
quantification over measurable subsets $B \subseteq K$ of positive $\mu$-measure. -/
@[simp, grind =] theorem hasConstantPositiveMeasureDim_iff {μ : Measure X} {K : Set X} :
    HasConstantPositiveMeasureDim μ K ↔
      ∀ B : Set X, MeasurableSet B → B ⊆ K → 0 < μ B → dimH B = dimH K := Iff.rfl

/-- The Hausdorff dimension of any measure on $X$ is nonnegative. -/
theorem zero_le_measureHausdorffDim (μ : Measure X) : 0 ≤ measureHausdorffDim μ := zero_le

/-- Every measurable set $B \subseteq X$ with $\mu(B) = 1$ bounds the Hausdorff dimension of $\mu$
from above: $\dim(\mu) \le \dim_H(B)$. -/
theorem measureHausdorffDim_le_of_measure_eq_one {μ : Measure X} {B : Set X}
    (hB : MeasurableSet B) (hμB : μ B = 1) : measureHausdorffDim μ ≤ dimH B :=
  iInf_le_of_le B <| iInf_le_of_le hB <| iInf_le _ hμB

/-- For a probability measure $\mu$, any measurable set $K \subseteq X$ with $\mu(K^c) = 0$
satisfies $\dim(\mu) \le \dim_H(K)$. -/
theorem measureHausdorffDim_le_of_compl_measure_eq_zero {μ : Measure X} [IsProbabilityMeasure μ]
    {K : Set X} (hK : MeasurableSet K) (hμK : μ Kᶜ = 0) : measureHausdorffDim μ ≤ dimH K :=
  measureHausdorffDim_le_of_measure_eq_one hK ((prob_compl_eq_zero_iff hK).mp hμK)

/-- The Hausdorff dimension of any probability measure on $X$ is at most $\dim_H(X)$. -/
theorem measureHausdorffDim_le_dimH_univ (μ : Measure X) [IsProbabilityMeasure μ] :
    measureHausdorffDim μ ≤ dimH (Set.univ : Set X) :=
  measureHausdorffDim_le_of_measure_eq_one MeasurableSet.univ measure_univ

/-- On a second-countable space whose open sets are measurable, the Hausdorff dimension of a
probability measure $\mu$ is at most the Hausdorff dimension of its topological support. -/
theorem measureHausdorffDim_le_dimH_support (μ : Measure X) [OpensMeasurableSpace X]
    [SecondCountableTopology X] [IsProbabilityMeasure μ] :
    measureHausdorffDim μ ≤ dimH μ.support :=
  measureHausdorffDim_le_of_compl_measure_eq_zero μ.isClosed_support.measurableSet
    μ.measure_compl_support

/-- If a probability measure $\mu$ satisfies $\mu(K^c) = 0$ on a measurable set $K$ and has
constant dimension $\delta$ on $K$, then $\dim_H(K) = \delta$. -/
theorem dimH_eq_of_hasConstantMeasureDim {μ : Measure X} [IsProbabilityMeasure μ]
    {K : Set X} (hK : MeasurableSet K) (hμK : μ Kᶜ = 0) {δ : ℝ≥0∞}
    (hP : HasConstantMeasureDim μ K δ) : dimH K = δ :=
  hP K hK Subset.rfl (by simp [(prob_compl_eq_zero_iff hK).mp hμK])

/-- If a probability measure $\mu$ satisfies $\mu(K^c) = 0$ on a measurable set $K$ and has
constant dimension $\delta$ on $K$, then $\dim(\mu) = \delta$. -/
theorem measureHausdorffDim_eq_of_hasConstantMeasureDim {μ : Measure X} [IsProbabilityMeasure μ]
    {K : Set X} (hK : MeasurableSet K) (hμK : μ Kᶜ = 0) {δ : ℝ≥0∞}
    (hP : HasConstantMeasureDim μ K δ) : measureHausdorffDim μ = δ := by
  refine le_antisymm (dimH_eq_of_hasConstantMeasureDim hK hμK hP ▸
    measureHausdorffDim_le_of_compl_measure_eq_zero hK hμK)
    (le_iInf₂ fun B hB ↦ le_iInf fun hB1 ↦ ?_)
  have hBK_pos : 0 < μ (B ∩ K) := by
    have hdiff : μ (B \ K) = 0 := measure_mono_null (fun x hx ↦ hx.2) hμK
    have hB_eq : μ (B ∩ K) = μ B := by rw [← measure_inter_add_sdiff B hK, hdiff, add_zero]
    simp [hB_eq, hB1]
  rw [← hP (B ∩ K) (hB.inter hK) inter_subset_right hBK_pos]
  exact dimH_mono inter_subset_left

/-- If a probability measure $\mu$ satisfies $\mu(K^c) = 0$ on a measurable set $K$ and satisfies
Property (P) on $K$, then $\dim(\mu) = \dim_H(K)$. -/
theorem measureHausdorffDim_eq_dimH_of_hasConstantPositiveMeasureDim {μ : Measure X}
    [IsProbabilityMeasure μ] {K : Set X} (hK : MeasurableSet K) (hμK : μ Kᶜ = 0)
    (hP : HasConstantPositiveMeasureDim μ K) : measureHausdorffDim μ = dimH K :=
  measureHausdorffDim_eq_of_hasConstantMeasureDim hK hμK hP

/-- If a probability measure $\mu$ satisfies $\mu(K^c) = 0$ on a measurable set $K$ and satisfies
Property (P) on $K$, then $\mu$ is a full-dimension probability measure on $K$. -/
theorem isFullDimensionMeasure_of_hasConstantPositiveMeasureDim {μ : Measure X}
    [IsProbabilityMeasure μ] {K : Set X} (hK : MeasurableSet K) (hμK : μ Kᶜ = 0)
    (hP : HasConstantPositiveMeasureDim μ K) : IsFullDimensionMeasure μ K :=
  ⟨‹_›, hμK, measureHausdorffDim_eq_dimH_of_hasConstantPositiveMeasureDim hK hμK hP⟩

/-- If a probability measure $\mu$ has constant dimension $\delta$ on the full space $X$, then
$\mu$ is a full-dimension space probability measure. -/
theorem isFullDimensionSpaceMeasure_of_hasConstantMeasureDim {μ : Measure X}
    [IsProbabilityMeasure μ] {δ : ℝ≥0∞}
    (hP : HasConstantMeasureDim μ (Set.univ : Set X) δ) :
    IsFullDimensionSpaceMeasure μ :=
  ⟨‹_›,
    (measureHausdorffDim_eq_of_hasConstantMeasureDim MeasurableSet.univ (by simp) hP).trans
      (dimH_eq_of_hasConstantMeasureDim MeasurableSet.univ (by simp) hP).symm⟩

/-- If a probability measure $\mu$ satisfies Property (P) on the full space $X$, then $\mu$ is a
full-dimension space probability measure. -/
theorem isFullDimensionSpaceMeasure_of_hasConstantPositiveMeasureDim {μ : Measure X}
    [IsProbabilityMeasure μ] (hP : HasConstantPositiveMeasureDim μ (Set.univ : Set X)) :
    IsFullDimensionSpaceMeasure μ :=
  isFullDimensionSpaceMeasure_of_hasConstantMeasureDim hP

/-- For any point $x \in X$, the Dirac probability measure $\delta_x$ satisfies Property (P) on
the singleton $\{x\}$. -/
theorem hasConstantPositiveMeasureDim_dirac (x : X) :
    HasConstantPositiveMeasureDim (Measure.dirac x) {x} :=
  fun _ _ hBx _ ↦ le_antisymm (dimH_mono hBx) (by simp)

/-- When singletons in $X$ are measurable, the Dirac measure $\delta_x$ is a full-dimension
probability measure on $\{x\}$. -/
theorem isFullDimensionMeasure_dirac [MeasurableSingletonClass X] (x : X) :
    IsFullDimensionMeasure (Measure.dirac x) {x} :=
  isFullDimensionMeasure_of_hasConstantPositiveMeasureDim (measurableSet_singleton x) (by simp)
    (hasConstantPositiveMeasureDim_dirac x)

/-- When singletons in $X$ are measurable, the Hausdorff dimension of a Dirac measure $\delta_x$ is
$0$. -/
@[simp, grind =] theorem measureHausdorffDim_dirac [MeasurableSingletonClass X] (x : X) :
    measureHausdorffDim (Measure.dirac x) = 0 := by
  simpa using (isFullDimensionMeasure_dirac x).2.2

/-- When singletons in $X$ are measurable and $x \ne y$, the Dirac measure $\delta_x$ is not a
full-dimension probability measure on $\{y\}$. -/
theorem not_isFullDimensionMeasure_dirac_of_ne [MeasurableSingletonClass X] {x y : X}
    (hxy : x ≠ y) : ¬ IsFullDimensionMeasure (Measure.dirac x) {y} := fun h ↦ by
  have hcompl : Measure.dirac x ({y} : Set X)ᶜ = 1 := by
    simp [mem_compl_iff, mem_singleton_iff, hxy]
  exact zero_ne_one (h.2.1 ▸ hcompl)

end MeasureTheory

end MeasureHausdorffDimension

section FlatTorusEndomorphism

open Set Filter Topology MeasureTheory Metric UnitAddTorus
open scoped ENNReal NNReal Topology Matrix

namespace Dynamics

/-- The canonical additive group homomorphism $\iota_n : \mathbb{Z}^n \to \mathbb{R}^n$ embedding
integer tuples into $n$-dimensional Euclidean space, aliased to `Dynamics.euclideanIntCastHom`. -/
abbrev intCastVec (n : ℕ) : (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n) :=
  euclideanIntCastHom n

/-- Definitional formula for `Dynamics.intCastVec`. -/
theorem intCastVec_def (n : ℕ) :
    intCastVec n =
      ⟨⟨fun m ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (m i : ℝ)),
          by ext i; simp⟩,
       fun x y ↦ by ext i; simp⟩ := rfl

/-- Coordinate evaluation of `Dynamics.intCastVec` at $i \in \mathrm{Fin}\,n$. -/
@[simp, grind =] theorem intCastVec_ofLp_apply (n : ℕ) (m : Fin n → ℤ) (i : Fin n) :
    (intCastVec n m).ofLp i = (m i : ℝ) := rfl

/-- The integer lattice $\mathbb{Z}^n$ viewed as an additive subgroup of $n$-dimensional Euclidean
space $\mathbb{R}^n$, aliased to `Dynamics.euclideanIntLattice`. -/
abbrev intLatticeSubgroup (n : ℕ) : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
  euclideanIntLattice n

/-- Definitional characterization of `Dynamics.intLatticeSubgroup` as the range of
`Dynamics.intCastVec`. -/
theorem intLatticeSubgroup_def (n : ℕ) : intLatticeSubgroup n = (intCastVec n).range := rfl

/-- A vector $x \in \mathbb{R}^n$ belongs to `Dynamics.intLatticeSubgroup` if and only if it is the
image of an integer vector $m \in \mathbb{Z}^n$ under `Dynamics.intCastVec`. -/
@[grind =] theorem mem_intLatticeSubgroup_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ intLatticeSubgroup n ↔ ∃ m : Fin n → ℤ, intCastVec n m = x := Iff.rfl

/-- Every nonzero integer tuple $m \in \mathbb{Z}^n$ embeds into $\mathbb{R}^n$ with Euclidean norm
at least $1$. -/
theorem norm_intCastVec_ge_one_of_ne_zero {n : ℕ} {m : Fin n → ℤ} (hm : m ≠ 0) :
    1 ≤ ‖intCastVec n m‖ :=
  one_le_norm_of_mem_euclideanIntLattice_ne_zero ⟨m, rfl⟩ fun h ↦
    hm (injective_euclideanIntCastHom n (h.trans (map_zero _).symm))

/-- Every nonzero element of the integer lattice subgroup $\mathbb{Z}^n \le \mathbb{R}^n$ has
Euclidean norm at least $1$. -/
theorem norm_ge_one_of_mem_intLatticeSubgroup {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ intLatticeSubgroup n) (hv0 : v ≠ 0) : 1 ≤ ‖v‖ :=
  one_le_norm_of_mem_euclideanIntLattice_ne_zero hv hv0

/-- The $n$-dimensional flat torus $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$, aliased to the
canonical quotient carrier `Dynamics.EuclideanTorus`. -/
abbrev FlatTorus (n : ℕ) : Type := EuclideanTorus n

/-- The canonical quotient additive group homomorphism $\pi_n : \mathbb{R}^n \to \mathbb{T}^n$,
aliased to `Dynamics.euclideanTorusMk`. -/
abbrev flatTorusQuotient (n : ℕ) : EuclideanSpace ℝ (Fin n) →+ FlatTorus n :=
  euclideanTorusMk n

/-- Definitional equality for `Dynamics.flatTorusQuotient`. -/
theorem flatTorusQuotient_def (n : ℕ) :
    flatTorusQuotient n = QuotientAddGroup.mk' (intLatticeSubgroup n) := rfl

/-- The canonical quotient projection $\pi_n : \mathbb{R}^n \to \mathbb{T}^n$ is surjective. -/
theorem flatTorusQuotient_surjective (n : ℕ) : Function.Surjective (flatTorusQuotient n) :=
  surjective_euclideanTorusMk n

/-- The canonical quotient projection $\pi_n : \mathbb{R}^n \to \mathbb{T}^n$ is an open quotient
map. -/
theorem isOpenQuotientMap_flatTorusQuotient (n : ℕ) : IsOpenQuotientMap (flatTorusQuotient n) :=
  isOpenQuotientMap_euclideanTorusMk n

/-- For $n > 0$, the $n$-dimensional flat torus $\mathbb{T}^n$ is nontrivial. -/
theorem nontrivial_flatTorus_of_pos {n : ℕ} (hn : 0 < n) : Nontrivial (FlatTorus n) :=
  have : NeZero n := ⟨hn.ne'⟩
  inferInstance

/-- Coordinatewise modulo-$1$ additive homomorphism from $\mathbb{R}^n$ to the product torus
`UnitAddTorus (Fin n)`, aliased to `Dynamics.euclideanToUnitAddTorusHom`. -/
abbrev toUnitAddTorusHom (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →+ UnitAddTorus (Fin n) :=
  euclideanToUnitAddTorusHom n

/-- Definitional formula for `Dynamics.toUnitAddTorusHom`. -/
theorem toUnitAddTorusHom_def (n : ℕ) :
    toUnitAddTorusHom n =
      { toFun := fun x i ↦ (x.ofLp i : UnitAddCircle)
        map_zero' := by ext i; simp
        map_add' := fun x y ↦ by ext i; simp } := rfl

/-- Coordinate evaluation of `Dynamics.toUnitAddTorusHom` at $i \in \mathrm{Fin}\,n$. -/
@[simp, grind =] theorem toUnitAddTorusHom_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : toUnitAddTorusHom n x i = (x.ofLp i : UnitAddCircle) := rfl

/-- The kernel of `Dynamics.toUnitAddTorusHom` coincides with the integer lattice subgroup
$\mathbb{Z}^n \le \mathbb{R}^n$. -/
theorem ker_toUnitAddTorusHom (n : ℕ) :
    (toUnitAddTorusHom n).ker = intLatticeSubgroup n :=
  ker_euclideanToUnitAddTorusHom n

/-- The coordinatewise modulo-$1$ homomorphism `Dynamics.toUnitAddTorusHom` is surjective. -/
theorem surjective_toUnitAddTorusHom (n : ℕ) :
    Function.Surjective (toUnitAddTorusHom n) :=
  surjective_euclideanToUnitAddTorusHom n

/-- The canonical additive group isomorphism between `Dynamics.FlatTorus n` and the product torus
`UnitAddTorus (Fin n)`, aliased to `Dynamics.euclideanTorusAddEquivUnitAddTorus`. -/
noncomputable abbrev flatTorusAddEquivUnitAddTorus (n : ℕ) :
    FlatTorus n ≃+ UnitAddTorus (Fin n) :=
  euclideanTorusAddEquivUnitAddTorus n

/-- Definitional formula for `Dynamics.flatTorusAddEquivUnitAddTorus`. -/
theorem flatTorusAddEquivUnitAddTorus_def (n : ℕ) :
    flatTorusAddEquivUnitAddTorus n =
      (QuotientAddGroup.quotientAddEquivOfEq (ker_toUnitAddTorusHom n).symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective (toUnitAddTorusHom n)
          (surjective_toUnitAddTorusHom n)) := rfl

/-- Evaluation of `Dynamics.flatTorusAddEquivUnitAddTorus` on a quotient class $\pi_n(x)$. -/
@[simp, grind =] theorem flatTorusAddEquivUnitAddTorus_flatTorusQuotient (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    flatTorusAddEquivUnitAddTorus n (flatTorusQuotient n x) = toUnitAddTorusHom n x := rfl

/-- Evaluation of the inverse of `Dynamics.flatTorusAddEquivUnitAddTorus` on
`Dynamics.toUnitAddTorusHom n x`. -/
@[grind =] theorem flatTorusAddEquivUnitAddTorus_symm_toUnitAddTorusHom (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (flatTorusAddEquivUnitAddTorus n).symm (toUnitAddTorusHom n x) = flatTorusQuotient n x :=
  euclideanTorusAddEquivUnitAddTorus_symm_toUnitAddTorusHom n x

/-- The canonical topological additive group isomorphism between `Dynamics.FlatTorus n` and
`UnitAddTorus (Fin n)`, aliased to `Dynamics.euclideanTorusContinuousAddEquivUnitAddTorus`. -/
noncomputable abbrev flatTorusContinuousAddEquivUnitAddTorus (n : ℕ) :
    FlatTorus n ≃ₜ+ UnitAddTorus (Fin n) :=
  euclideanTorusContinuousAddEquivUnitAddTorus n

/-- Underlying additive equivalence of `Dynamics.flatTorusContinuousAddEquivUnitAddTorus`. -/
theorem flatTorusContinuousAddEquivUnitAddTorus_def (n : ℕ) :
    (flatTorusContinuousAddEquivUnitAddTorus n).toAddEquiv =
      flatTorusAddEquivUnitAddTorus n := rfl

/-- Evaluation of `Dynamics.flatTorusContinuousAddEquivUnitAddTorus` on $\pi_n(x)$. -/
@[simp, grind =] theorem flatTorusContinuousAddEquivUnitAddTorus_flatTorusQuotient (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    flatTorusContinuousAddEquivUnitAddTorus n (flatTorusQuotient n x) =
      toUnitAddTorusHom n x := rfl

/-- Evaluation of the inverse of `Dynamics.flatTorusContinuousAddEquivUnitAddTorus` on
`Dynamics.toUnitAddTorusHom n x`. -/
@[grind =] theorem flatTorusContinuousAddEquivUnitAddTorus_symm_toUnitAddTorusHom (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (flatTorusContinuousAddEquivUnitAddTorus n).symm (toUnitAddTorusHom n x) =
      flatTorusQuotient n x :=
  euclideanTorusContinuousAddEquivUnitAddTorus_symm_toUnitAddTorusHom n x

/-- The canonical quotient projection $\pi_n : \mathbb{R}^n \to \mathbb{T}^n$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_flatTorusQuotient (n : ℕ) : LipschitzWith 1 (flatTorusQuotient n) :=
  lipschitzWith_one_euclideanTorusMk n

/-- For all $x, y \in \mathbb{R}^n$, the quotient distance on $\mathbb{T}^n$ between $\pi_n(x)$ and
$\pi_n(y)$ is at most the Euclidean distance $\mathrm{dist}(x, y)$. -/
theorem dist_flatTorusQuotient_le (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (flatTorusQuotient n x) (flatTorusQuotient n y) ≤ dist x y :=
  dist_euclideanTorusMk_le n x y

/-- Whenever $\mathrm{dist}(x, y) \le 1/2$ in $\mathbb{R}^n$, the quotient projection $\pi_n$
preserves the exact distance between $x$ and $y$. -/
theorem dist_flatTorusQuotient_eq_of_dist_le_half {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : dist x y ≤ 1 / 2) :
    dist (flatTorusQuotient n x) (flatTorusQuotient n y) = dist x y :=
  dist_euclideanTorusMk_eq_of_dist_le_half hxy

/-- On any Euclidean open ball of radius $r \le 1/4$, the quotient projection $\pi_n$ preserves
pairwise distances. -/
theorem isometryOn_flatTorusQuotient_ball {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : r ≤ 1 / 4) : ∀ x ∈ Metric.ball c r, ∀ y ∈ Metric.ball c r,
      dist (flatTorusQuotient n x) (flatTorusQuotient n y) = dist x y :=
  fun _ hx _ hy ↦ dist_euclideanTorusMk_eq_of_mem_ball hr hx hy

/-- The quotient projection $\pi_n : \mathbb{R}^n \to \mathbb{T}^n$ preserves the Hausdorff
dimension of every subset $E \subseteq \mathbb{R}^n$. -/
theorem dimH_image_flatTorusQuotient (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (flatTorusQuotient n '' E) = dimH E := by
  refine le_antisymm ((lipschitzWith_one_flatTorusQuotient n).dimH_image_le E) ?_
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  have hcover : E = ⋃ c : D, E ∩ Metric.ball (c : EuclideanSpace ℝ (Fin n)) (1 / 4) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, Metric.mem_ball, Subtype.exists]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    rcases Metric.dense_iff.mp hD_dense x (1 / 4) (by norm_num) with ⟨c, hcB, hcD⟩
    rw [Metric.mem_ball, dist_comm] at hcB
    exact ⟨c, hcD, hx, hcB⟩
  have hcount : Countable D := hD_count.to_subtype
  conv_lhs => rw [hcover]
  rw [dimH_iUnion]
  refine iSup_le fun c ↦ ?_
  set S := E ∩ Metric.ball (c : EuclideanSpace ℝ (Fin n)) (1 / 4)
  have hiso : Isometry (fun p : S ↦ flatTorusQuotient n p.val) :=
    Isometry.of_dist_eq fun p q ↦
      isometryOn_flatTorusQuotient_ball c.val le_rfl p.val p.property.2 q.val q.property.2
  have himg : (fun p : S ↦ flatTorusQuotient n p.val) '' (univ : Set S) =
      flatTorusQuotient n '' S := by ext z; simp [S]
  have hval : (Subtype.val : S → EuclideanSpace ℝ (Fin n)) '' (univ : Set S) = S := by simp
  have hdimS : dimH S = dimH (flatTorusQuotient n '' S) := calc
    dimH S = dimH ((Subtype.val : S → EuclideanSpace ℝ (Fin n)) '' (univ : Set S)) := by
      rw [hval]
    _ = dimH (univ : Set S) := isometry_subtypeVal.dimH_image _
    _ = dimH (flatTorusQuotient n '' S) := by rw [← himg, hiso.dimH_image]
  rw [hdimS]
  exact dimH_mono (image_mono inter_subset_left)

/-- For every subset $B \subseteq \mathbb{T}^n$, the preimage $\pi_n^{-1}(B) \subseteq \mathbb{R}^n$
has the same Hausdorff dimension as $B$. -/
theorem dimH_preimage_flatTorusQuotient (n : ℕ) (B : Set (FlatTorus n)) :
    dimH (flatTorusQuotient n ⁻¹' B) = dimH B := by
  rw [← dimH_image_flatTorusQuotient n (flatTorusQuotient n ⁻¹' B),
    (flatTorusQuotient_surjective n).image_preimage]

/-- The Hausdorff dimension of the $n$-dimensional flat torus $\mathbb{T}^n$ is $n$. -/
@[simp] theorem dimH_flatTorus (n : ℕ) : dimH (univ : Set (FlatTorus n)) = n := by
  rw [← dimH_preimage_flatTorusQuotient n univ, preimage_univ,
    Real.dimH_univ_eq_finrank (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace_fin]

/-- Normalized Haar probability measure on $\mathbb{T}^n$, defined as the pushforward along
$\pi_n$ of Lebesgue volume restricted to the unit fundamental cube $(0, 1]^n$. -/
@[expose] noncomputable def flatTorusHaarMeasure (n : ℕ) : Measure (FlatTorus n) :=
  (volume.restrict (Set.pi univ fun _ : Fin n ↦ Ioc (0 : ℝ) 1)).map
    (flatTorusQuotient n ∘ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm)

/-- Definitional formula for `Dynamics.flatTorusHaarMeasure`. -/
theorem flatTorusHaarMeasure_def (n : ℕ) :
    flatTorusHaarMeasure n =
      (volume.restrict (Set.pi univ fun _ : Fin n ↦ Ioc (0 : ℝ) 1)).map
        (flatTorusQuotient n ∘
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm) := rfl

/-- Normalized Haar measure `Dynamics.flatTorusHaarMeasure` on $\mathbb{T}^n$ is a probability
measure. -/
instance instIsProbabilityMeasureFlatTorusHaarMeasure (n : ℕ) :
    IsProbabilityMeasure (flatTorusHaarMeasure n) := by
  refine ⟨?_⟩
  have hmeas : Measurable
      (flatTorusQuotient n ∘ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm) :=
    ((lipschitzWith_one_flatTorusQuotient n).continuous.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous).measurable
  rw [flatTorusHaarMeasure, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, volume_pi_pi]
  simp [Real.volume_Ioc]

/-- Pushing `Dynamics.flatTorusHaarMeasure` forward along
`Dynamics.flatTorusContinuousAddEquivUnitAddTorus` yields the product Haar `volume` measure on
`UnitAddTorus (Fin n)`. -/
@[simp, grind =]
theorem map_flatTorusContinuousAddEquivUnitAddTorus_flatTorusHaarMeasure (n : ℕ) :
    (flatTorusHaarMeasure n).map (flatTorusContinuousAddEquivUnitAddTorus n) =
      (volume : Measure (UnitAddTorus (Fin n))) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have hmeas₁ : Measurable (flatTorusContinuousAddEquivUnitAddTorus n) :=
    (flatTorusContinuousAddEquivUnitAddTorus n).continuous.measurable
  have hmeas₂ : Measurable (flatTorusQuotient n ∘ e.symm) :=
    ((lipschitzWith_one_flatTorusQuotient n).continuous.comp e.symm.continuous).measurable
  let π : (Fin n → ℝ) → UnitAddTorus (Fin n) := fun x i ↦ (x i : UnitAddCircle)
  have hπ_cont : Continuous π := TauCeti.UnitAddTorus.isOpenQuotientMap_coe.continuous
  have hcomp :
      (flatTorusContinuousAddEquivUnitAddTorus n) ∘ (flatTorusQuotient n ∘ e.symm) = π := by
    ext x i
    rfl
  rw [flatTorusHaarMeasure, Measure.map_map hmeas₁ hmeas₂, hcomp,
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hπ_cont.measurable (MeasurableSet.univ_pi hs),
    Measure.restrict_apply (hπ_cont.measurable (MeasurableSet.univ_pi hs))]
  have hpre : π ⁻¹' Set.pi univ s ∩ (Set.pi univ fun _ : Fin n ↦ Ioc (0 : ℝ) 1) =
      Set.pi univ fun i : Fin n ↦
        ((↑) : ℝ → UnitAddCircle) ⁻¹' s i ∩ Ioc (0 : ℝ) (0 + 1) := by
    ext x
    simp only [π, mem_inter_iff, mem_preimage, Set.mem_pi, mem_univ, forall_true_left,
      mem_Ioc, zero_add]
    exact forall_and.symm
  rw [hpre, MeasureTheory.volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← AddCircle.add_projection_respects_measure (1 : ℝ) 0 (hs i),
    AddCircle.volume_eq_smul_haarAddCircle]
  simp

/-- The canonical topological group isomorphism `Dynamics.flatTorusContinuousAddEquivUnitAddTorus`
is measure-preserving between `Dynamics.flatTorusHaarMeasure` and `volume` on
`UnitAddTorus (Fin n)`. -/
theorem measurePreserving_flatTorusContinuousAddEquivUnitAddTorus (n : ℕ) :
    MeasurePreserving (flatTorusContinuousAddEquivUnitAddTorus n)
      (flatTorusHaarMeasure n) (volume : Measure (UnitAddTorus (Fin n))) :=
  ⟨(flatTorusContinuousAddEquivUnitAddTorus n).continuous.measurable,
    map_flatTorusContinuousAddEquivUnitAddTorus_flatTorusHaarMeasure n⟩

/-- Every subset $E \subseteq (\mathrm{Fin}\,n \to \mathbb{R})$ of positive Lebesgue measure has
Hausdorff dimension $n$. -/
theorem dimH_eq_of_volume_pos_pi_fin {n : ℕ} {E : Set (Fin n → ℝ)}
    (hE : 0 < volume E) : dimH E = n := by
  refine le_antisymm ((dimH_mono (subset_univ E)).trans_eq (Real.dimH_univ_pi_fin n)) ?_
  have hne : μH[(Fintype.card (Fin n) : ℝ≥0)] E ≠ 0 := by
    rw [NNReal.coe_natCast, hausdorffMeasure_pi_real]
    exact hE.ne'
  simpa [Fintype.card_fin] using le_dimH_of_hausdorffMeasure_ne_zero hne

/-- Normalized Haar measure on $\mathbb{T}^n$ assigns constant Hausdorff dimension $n$ to every
measurable subset of positive measure. -/
theorem hasConstantMeasureDim_flatTorusHaarMeasure (n : ℕ) :
    HasConstantMeasureDim (flatTorusHaarMeasure n) (univ : Set (FlatTorus n)) n := by
  intro B hB _ hBpos
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have hmeas : Measurable (flatTorusQuotient n ∘ e.symm) :=
    ((lipschitzWith_one_flatTorusQuotient n).continuous.comp e.symm.continuous).measurable
  rw [flatTorusHaarMeasure, Measure.map_apply hmeas hB, Measure.restrict_apply (hmeas hB)] at hBpos
  set E :=
    (flatTorusQuotient n ∘ e.symm) ⁻¹' B ∩ Set.pi univ fun _ : Fin n ↦ Ioc (0 : ℝ) 1
  have hdimE : dimH E = n := dimH_eq_of_volume_pos_pi_fin hBpos
  refine le_antisymm ((dimH_mono (subset_univ B)).trans_eq (dimH_flatTorus n)) ?_
  have hsub : E ⊆ e '' (flatTorusQuotient n ⁻¹' B) := fun x hx ↦
    ⟨e.symm x, hx.1, e.apply_symm_apply x⟩
  have hle : (n : ℝ≥0∞) ≤ dimH (e '' (flatTorusQuotient n ⁻¹' B)) :=
    hdimE ▸ dimH_mono hsub
  rwa [e.dimH_image, dimH_preimage_flatTorusQuotient] at hle

/-- Normalized Haar measure on $\mathbb{T}^n$ satisfies Property (P) on the full torus. -/
theorem hasConstantPositiveMeasureDim_flatTorusHaarMeasure (n : ℕ) :
    HasConstantPositiveMeasureDim (flatTorusHaarMeasure n) (univ : Set (FlatTorus n)) := by
  rw [HasConstantPositiveMeasureDim, dimH_flatTorus]
  exact hasConstantMeasureDim_flatTorusHaarMeasure n

/-- Normalized Haar measure on $\mathbb{T}^n$ is a full-dimension space probability measure. -/
theorem isFullDimensionSpaceMeasure_flatTorusHaarMeasure (n : ℕ) :
    IsFullDimensionSpaceMeasure (flatTorusHaarMeasure n) :=
  isFullDimensionSpaceMeasure_of_hasConstantPositiveMeasureDim
    (hasConstantPositiveMeasureDim_flatTorusHaarMeasure n)

/-- Normalized Haar measure on $\mathbb{T}^n$ is a full-dimension probability measure on the full
torus $\mathbb{T}^n$. -/
theorem isFullDimensionMeasure_flatTorusHaarMeasure (n : ℕ) :
    IsFullDimensionMeasure (flatTorusHaarMeasure n) (univ : Set (FlatTorus n)) :=
  isFullDimensionMeasure_univ_iff.mpr (isFullDimensionSpaceMeasure_flatTorusHaarMeasure n)

/-- The Hausdorff dimension of normalized Haar measure on $\mathbb{T}^n$ equals $n$. -/
@[simp] theorem measureHausdorffDim_flatTorusHaarMeasure (n : ℕ) :
    measureHausdorffDim (flatTorusHaarMeasure n) = n := by
  rw [(isFullDimensionSpaceMeasure_flatTorusHaarMeasure n).2, dimH_flatTorus]

/-- For $n > 0$, no Dirac measure $\delta_x$ on $\mathbb{T}^n$ is a full-dimension space
probability measure. -/
theorem not_isFullDimensionSpaceMeasure_dirac_flatTorus {n : ℕ} (hn : 0 < n)
    (x : FlatTorus n) : ¬ IsFullDimensionSpaceMeasure (Measure.dirac x) := by
  intro h
  have h0 : measureHausdorffDim (Measure.dirac x) = 0 := measureHausdorffDim_dirac x
  have hn0 : (n : ℝ≥0∞) = 0 := by
    rw [← dimH_flatTorus n, ← h.2, h0]
  exact hn.ne' (Nat.cast_eq_zero.mp hn0)

/-- For $n > 0$, no Dirac measure $\delta_x$ on $\mathbb{T}^n$ has constant measure dimension
$\delta$ on $\mathbb{T}^n$. -/
theorem not_hasConstantMeasureDim_dirac_flatTorus {n : ℕ} (hn : 0 < n)
    (x : FlatTorus n) (δ : ℝ≥0∞) :
    ¬ HasConstantMeasureDim (Measure.dirac x) (univ : Set (FlatTorus n)) δ := by
  intro h
  exact not_isFullDimensionSpaceMeasure_dirac_flatTorus hn x
    (isFullDimensionSpaceMeasure_of_hasConstantMeasureDim h)

/-- For $n > 0$, no Dirac measure $\delta_x$ on $\mathbb{T}^n$ satisfies Property (P) on the full
torus $\mathbb{T}^n$. -/
theorem not_hasConstantPositiveMeasureDim_dirac_flatTorus {n : ℕ} (hn : 0 < n)
    (x : FlatTorus n) :
    ¬ HasConstantPositiveMeasureDim (Measure.dirac x) (univ : Set (FlatTorus n)) :=
  not_hasConstantMeasureDim_dirac_flatTorus hn x (dimH (univ : Set (FlatTorus n)))

/-- The continuous real linear endomorphism $T_{\mathbb{R}} : \mathbb{R}^n \to \mathbb{R}^n$
induced by an integer matrix $T \in M_n(\mathbb{Z})$, aliased to
`Dynamics.euclideanMatrixCLM`. -/
noncomputable abbrev matrixRealLin {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  euclideanMatrixCLM T

/-- Definitional formula for `Dynamics.matrixRealLin`. -/
theorem matrixRealLin_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    matrixRealLin T =
      let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
      e.symm.toContinuousLinearMap.comp
        ((Matrix.toLin' (T.map (Int.castRingHom ℝ))).toContinuousLinearMap.comp
          e.toContinuousLinearMap) := by
  ext x i
  rfl

/-- Coordinate representation (`WithLp.ofLp`) of `Dynamics.matrixRealLin T x` via matrix-vector
multiplication by the real cast of $T$. -/
@[simp, grind =] theorem ofLp_matrixRealLin {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (matrixRealLin T x).ofLp = (T.map (Int.castRingHom ℝ)).mulVec x.ofLp := rfl

/-- The toral endomorphism $\bar{T} : \mathbb{T}^n \to+ \mathbb{T}^n$ descended from an integer
matrix $T \in M_n(\mathbb{Z})$, aliased to `Dynamics.toralEndo`. -/
noncomputable abbrev toralEndomorphism {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    FlatTorus n →+ FlatTorus n :=
  toralEndo T

/-- Definitional characterization of `Dynamics.toralEndomorphism` via `QuotientAddGroup.map`. -/
theorem toralEndomorphism_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    toralEndomorphism T =
      QuotientAddGroup.map (intLatticeSubgroup n) (intLatticeSubgroup n)
        (matrixRealLin T).toAddMonoidHom (fun _ hv ↦ by
          rcases mem_intLatticeSubgroup_iff.mp hv with ⟨m, rfl⟩
          refine mem_intLatticeSubgroup_iff.mpr ⟨T.mulVec m, ?_⟩
          ext i
          simp [matrixRealLin, intCastVec, Matrix.mulVec, dotProduct]) := by
  refine AddMonoidHom.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := flatTorusQuotient_surjective n z
  rfl

/-- Intertwining identity $\bar{T}(\pi_n(x)) = \pi_n(T_{\mathbb{R}}(x))$ for the toral endomorphism
induced by $T \in M_n(\mathbb{Z})$. -/
@[simp, grind =]
theorem toralEndomorphism_flatTorusQuotient {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    toralEndomorphism T (flatTorusQuotient n x) = flatTorusQuotient n (matrixRealLin T x) := rfl

/-- The identity matrix $1 \in M_n(\mathbb{Z})$ induces the identity additive group homomorphism on
`Dynamics.FlatTorus n`. -/
theorem toralEndomorphism_one (n : ℕ) :
    toralEndomorphism (1 : Matrix (Fin n) (Fin n) ℤ) = AddMonoidHom.id (FlatTorus n) :=
  toralEndo_one

/-- Matrix multiplication of integer matrices $T, S \in M_n(\mathbb{Z})$ corresponds to composition
of their induced toral endomorphisms on $\mathbb{T}^n$. -/
theorem toralEndomorphism_mul {n : ℕ} (T S : Matrix (Fin n) (Fin n) ℤ) :
    toralEndomorphism (T * S) = (toralEndomorphism T).comp (toralEndomorphism S) :=
  toralEndo_mul T S

/-- Every integer toral endomorphism $\bar{T} : \mathbb{T}^n \to \mathbb{T}^n$ is continuous. -/
@[fun_prop] theorem continuous_toralEndomorphism {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    Continuous (toralEndomorphism T) :=
  continuous_toralEndo T

/-- Every integer toral endomorphism $\bar{T} : \mathbb{T}^n \to \mathbb{T}^n$ is Borel
measurable. -/
@[fun_prop] theorem measurable_toralEndomorphism {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    Measurable (toralEndomorphism T) := (continuous_toralEndomorphism T).measurable

/-- The continuous real linear equivalence $T_{\mathbb{R}} : \mathbb{R}^n \simeq_L \mathbb{R}^n$
induced by a nonsingular integer matrix $T \in M_n(\mathbb{Z})$ with $\det(T) \ne 0$. -/
@[expose] noncomputable def matrixRealEquiv {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (hT : T.det ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let eLp := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have hdetEq : (T.map (Int.castRingHom ℝ)).det = (T.det : ℝ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) T).symm
  have hdet : IsUnit (T.map (Int.castRingHom ℝ)).det := by
    rw [hdetEq, isUnit_iff_ne_zero]
    exact_mod_cast hT
  let eMat : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    Matrix.toLin'OfInv (Matrix.nonsing_inv_mul (T.map (Int.castRingHom ℝ)) hdet)
      (Matrix.mul_nonsing_inv (T.map (Int.castRingHom ℝ)) hdet)
  eLp.trans (eMat.toContinuousLinearEquiv.trans eLp.symm)

/-- Underlying continuous linear map of `Dynamics.matrixRealEquiv` coincides with
`Dynamics.matrixRealLin`. -/
theorem matrixRealEquiv_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (hT : T.det ≠ 0) :
    (matrixRealEquiv T hT).toContinuousLinearMap = matrixRealLin T := by
  ext x i
  rfl

/-- Evaluation of `Dynamics.matrixRealEquiv` agrees with `Dynamics.matrixRealLin`. -/
@[simp, grind =] theorem matrixRealEquiv_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (hT : T.det ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    matrixRealEquiv T hT x = matrixRealLin T x := rfl

/-- Evaluation of the inverse of `Dynamics.matrixRealEquiv` via multiplication by the nonsingular
real inverse matrix $(T_{\mathbb{R}})^{-1}$. -/
@[simp, grind =] theorem matrixRealEquiv_symm_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (hT : T.det ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    (matrixRealEquiv T hT).symm x =
      WithLp.toLp 2 ((T.map (Int.castRingHom ℝ))⁻¹.mulVec x.ofLp) := rfl

/-- If $T \in M_n(\mathbb{Z})$ satisfies $\det(T) \ne 0$, then the induced toral endomorphism
$\bar{T} : \mathbb{T}^n \to \mathbb{T}^n$ is surjective. -/
theorem toralEndomorphism_surjective {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} (hT : T.det ≠ 0) :
    Function.Surjective (toralEndomorphism T) := by
  intro z
  obtain ⟨y, rfl⟩ := flatTorusQuotient_surjective n z
  refine ⟨flatTorusQuotient n ((matrixRealEquiv T hT).symm y), ?_⟩
  rw [toralEndomorphism_flatTorusQuotient, ← matrixRealEquiv_apply T hT,
    ContinuousLinearEquiv.apply_symm_apply]

/-- If $T \in M_n(\mathbb{Z})$ satisfies $\det(T) \ne 0$, then preimages under the toral
endomorphism $\bar{T}$ preserve Hausdorff dimension for every subset $B \subseteq \mathbb{T}^n$. -/
theorem dimH_preimage_toralEndomorphism {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ}
    (hT : T.det ≠ 0) (B : Set (FlatTorus n)) : dimH (toralEndomorphism T ⁻¹' B) = dimH B := by
  rw [← dimH_preimage_flatTorusQuotient n (toralEndomorphism T ⁻¹' B), ← preimage_comp]
  have hcomp : toralEndomorphism T ∘ flatTorusQuotient n =
      flatTorusQuotient n ∘ matrixRealEquiv T hT :=
    funext (toralEndomorphism_flatTorusQuotient T)
  rw [hcomp, preimage_comp, (matrixRealEquiv T hT).dimH_preimage]
  exact dimH_preimage_flatTorusQuotient n B

/-- If $F \subseteq \mathbb{R}^n$ satisfies the self-affine digit-set equation
$T_{\mathbb{R}}(F) = \bigcup_{a \in A} (F + \iota_n(a))$ for a nonempty integer digit set
$A \subseteq \mathbb{Z}^n$, then its quotient image $\pi_n(F) \subseteq \mathbb{T}^n$ is strictly
$\bar{T}$-invariant: $\bar{T}(\pi_n(F)) = \pi_n(F)$. -/
theorem image_toralEndomorphism_image_flatTorusQuotient {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {A : Set (Fin n → ℤ)} (hA : A.Nonempty)
    (hF : matrixRealLin T '' F = ⋃ a ∈ A, (fun y ↦ y + intCastVec n a) '' F) :
    toralEndomorphism T '' (flatTorusQuotient n '' F) = flatTorusQuotient n '' F := by
  have hcomp : toralEndomorphism T ∘ flatTorusQuotient n =
      flatTorusQuotient n ∘ matrixRealLin T := funext (toralEndomorphism_flatTorusQuotient T)
  rw [← image_comp, hcomp, image_comp, hF, image_iUnion₂]
  have hshift (a : Fin n → ℤ) :
      flatTorusQuotient n '' ((fun y ↦ y + intCastVec n a) '' F) = flatTorusQuotient n '' F := by
    have h0 : flatTorusQuotient n (intCastVec n a) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
    rw [← image_comp]
    congr 1
    ext y
    rw [Function.comp_apply, map_add, h0, add_zero]
  simp_rw [hshift]
  exact biUnion_const hA (flatTorusQuotient n '' F)

/-- The toral endomorphism of $\mathbb{T}^2$ induced by Arnold's cat matrix `TauCeti.catMap` is
surjective. -/
theorem toralEndomorphism_catMap_surjective :
    Function.Surjective (toralEndomorphism TauCeti.catMap) :=
  toralEndomorphism_surjective (by simp [TauCeti.det_catMap])

/-- Preimages under the Arnold cat toral endomorphism `toralEndomorphism TauCeti.catMap` on
$\mathbb{T}^2$ preserve Hausdorff dimension. -/
@[simp] theorem dimH_preimage_toralEndomorphism_catMap (B : Set (FlatTorus 2)) :
    dimH (toralEndomorphism TauCeti.catMap ⁻¹' B) = dimH B :=
  dimH_preimage_toralEndomorphism (by simp [TauCeti.det_catMap]) B

/-- Explicit coordinate formula $(x_0, x_1) \mapsto (2 x_0 + x_1, x_0 + x_1)$ for the real linear
lift `Dynamics.matrixRealLin` of Arnold's cat matrix `TauCeti.catMap` on $\mathbb{R}^2$. -/
theorem ofLp_matrixRealLin_catMap (x : EuclideanSpace ℝ (Fin 2)) :
    (matrixRealLin TauCeti.catMap x).ofLp = ![2 * x.ofLp 0 + x.ofLp 1, x.ofLp 0 + x.ofLp 1] := by
  ext i
  fin_cases i <;> simp [TauCeti.catMap_def, Matrix.mulVec, dotProduct]

end Dynamics

end FlatTorusEndomorphism
