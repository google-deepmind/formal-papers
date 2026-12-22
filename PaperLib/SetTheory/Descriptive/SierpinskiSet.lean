module

public import PaperLib.SetTheory.Descriptive.BernsteinSet
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.SetTheory.Descriptive.LuzinSet
import TauCeti.MeasureTheory.Constructions.Polish.Perfect
import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet
import TauCeti.Topology.MetricSpace.Perfect

/-!
# Sierpiński Sets in Measure and Polish Spaces

This module formalizes the hereditary `σ`-ideal condition for Sierpiński sets in measurable
spaces equipped with a measure `μ` (`Descriptive.IsSierpinskiSet μ S`: `S ∩ A` is countable for
every outer-null set `μ A = 0`), together with the canonical textbook notion requiring
uncountability (`Descriptive.IsUncountableSierpinskiSet μ S`: `¬ S.Countable ∧`
`IsSierpinskiSet μ S`). Note that every countable subset satisfies the weak hereditary condition
vacuously, whereas canonical Sierpiński sets are uncountable.

We establish equivalent characterizations via `NullMeasurableSet` and `MeasurableSet` null sets,
`σ`-ideal closure and atomless outer-measure properties, contravariance under absolute
continuity, invariance under quasi-measure-preserving maps, Borel/measurable equivalences,
additive group translations, and nonzero real affine maps, the continuum-cardinality obstruction
to containing nonempty perfect or uncountable closed `μ`-null subsets in complete metric spaces,
and the ternary Cantor-set and Bernstein-set obstructions on `(ℝ, volume)`.

## Main declarations

- `Descriptive.IsSierpinskiSet`, `Descriptive.IsUncountableSierpinskiSet`,
  `Descriptive.isSierpinskiSet_def`, `Descriptive.isSierpinskiSet_iff`,
  `Descriptive.isSierpinskiSet_iff_nullMeasurableSet`,
  `Descriptive.isSierpinskiSet_iff_measurableSet`, `Descriptive.isSierpinskiSet_tfae`,
  `Descriptive.isUncountableSierpinskiSet_iff`,
  `Descriptive.isUncountableSierpinskiSet_iff_measurableSet`: weak (`σ`-ideal) and canonical
  uncountable `μ`-Sierpiński sets and their null-measurable and measurable hull
  characterizations.
- `Descriptive.IsSierpinskiSet.mono`, `Descriptive.isSierpinskiSet_empty`,
  `Set.Countable.isSierpinskiSet`, `Descriptive.IsSierpinskiSet.union`,
  `Descriptive.IsSierpinskiSet.iUnion`, `Descriptive.IsSierpinskiSet.sdiff`,
  `Descriptive.IsSierpinskiSet.countable_of_measure_zero_of_subset`,
  `Descriptive.IsSierpinskiSet.measure_ne_zero_of_not_countable`,
  `Descriptive.IsSierpinskiSet.measure_eq_zero_iff_countable`,
  `Descriptive.IsUncountableSierpinskiSet.measure_pos`: `σ`-ideal closure and outer-measure
  positivity.
- `Descriptive.IsSierpinskiSet.of_absolutelyContinuous`,
  `Descriptive.isSierpinskiSet_smul_measure_iff`,
  `Descriptive.IsSierpinskiSet.image_of_quasiMeasurePreserving`,
  `Descriptive.isSierpinskiSet_measurableEquiv_image_iff`,
  `Descriptive.isSierpinskiSet_map_measurableEquiv_image_iff`,
  `MeasureTheory.MeasurePreserving.isSierpinskiSet_measurableEquiv_image_iff`,
  `Descriptive.isSierpinskiSet_image_add_right_iff`,
  `Descriptive.isSierpinskiSet_volume_image_affine_iff`,
  `Descriptive.isUncountableSierpinskiSet_volume_image_affine_iff`: measure, Borel-isomorphism,
  translation, and real affine transfer.
- `Descriptive.IsSierpinskiSet.continuum_le_card_sdiff_of_perfect_nonempty_measure_zero`,
  `Descriptive.IsSierpinskiSet.continuum_le_card_sdiff_of_isClosed_not_countable_measure_zero`,
  `Descriptive.not_isSierpinskiSet_cantorSet`, `Descriptive.not_isSierpinskiSet_Icc_of_lt`,
  `Descriptive.not_isSierpinskiSet_of_isOpen_nonempty`,
  `Descriptive.IsSierpinskiSet.interior_eq_empty_real`,
  `Descriptive.IsBernsteinSet.not_isSierpinskiSet_volume`,
  `Descriptive.not_isUncountableSierpinskiSet_range_ratCast`: null perfect, Cantor, and
  Bernstein obstructions.

## References

* Rafał Filipów, Adam Kwela, *Spaces not distinguishing ideal pointwise and $\sigma$-uniform
  convergence*, arXiv:2308.09557 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Descriptive

section DefinitionAndClosure

open Set MeasureTheory
open scoped ENNReal

/-- Let `X` be a measurable space equipped with a measure `μ`. A subset `S ⊆ X` satisfies the
hereditary (`σ`-ideal) **`μ`-Sierpiński property** (`Descriptive.IsSierpinskiSet μ S`) if for
every subset `A ⊆ X` with outer measure `μ A = 0`, the intersection `S ∩ A` is countable.

Note that this predicate does not require `S` to be uncountable (so every countable set satisfies
it vacuously); for the canonical textbook definition requiring `¬ S.Countable`, see
`Descriptive.IsUncountableSierpinskiSet`. -/
@[expose] def IsSierpinskiSet {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) : Prop :=
  ∀ A : Set X, μ A = 0 → (S ∩ A).Countable

/-- Canonical textbook Sierpiński set: a subset `S ⊆ X` is an **uncountable `μ`-Sierpiński set**
(`Descriptive.IsUncountableSierpinskiSet μ S`) if `S` is uncountable and meets every `μ`-null
subset `A ⊆ X` in a countable set (`IsSierpinskiSet μ S`). -/
@[expose] def IsUncountableSierpinskiSet {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) : Prop :=
  ¬ S.Countable ∧ IsSierpinskiSet μ S

variable {X : Type*} [MeasurableSpace X] {μ μ₁ μ₂ : Measure X} {S S₁ S₂ T A : Set X}

/-- Definitional unfolding of `Descriptive.IsSierpinskiSet`. -/
lemma isSierpinskiSet_def (μ : Measure X) (S : Set X) :
    IsSierpinskiSet μ S = (∀ A : Set X, μ A = 0 → (S ∩ A).Countable) :=
  rfl

/-- Characterization of `Descriptive.IsSierpinskiSet`. -/
theorem isSierpinskiSet_iff :
    IsSierpinskiSet μ S ↔ ∀ A : Set X, μ A = 0 → (S ∩ A).Countable :=
  Iff.rfl

/-- Characterization of canonical uncountable `μ`-Sierpiński sets. -/
theorem isUncountableSierpinskiSet_iff :
    IsUncountableSierpinskiSet μ S ↔
      ¬ S.Countable ∧ ∀ A : Set X, μ A = 0 → (S ∩ A).Countable :=
  Iff.rfl

/-- Every canonical uncountable `μ`-Sierpiński set is uncountable. -/
theorem IsUncountableSierpinskiSet.not_countable (hS : IsUncountableSierpinskiSet μ S) :
    ¬ S.Countable :=
  hS.1

/-- Every canonical uncountable `μ`-Sierpiński set satisfies the hereditary `σ`-ideal condition
`Descriptive.IsSierpinskiSet`. -/
theorem IsUncountableSierpinskiSet.isSierpinskiSet (hS : IsUncountableSierpinskiSet μ S) :
    IsSierpinskiSet μ S :=
  hS.2

/-- No countable set is a canonical uncountable `μ`-Sierpiński set. -/
theorem not_isUncountableSierpinskiSet_of_countable (hS : S.Countable) :
    ¬ IsUncountableSierpinskiSet μ S :=
  fun h ↦ h.1 hS

/-- Every `μ`-null set `A ⊆ X` meets a `μ`-Sierpiński set `S` in a countable set `S ∩ A`. -/
theorem IsSierpinskiSet.inter_countable_of_measure_zero (hS : IsSierpinskiSet μ S)
    (hA : μ A = 0) : (S ∩ A).Countable :=
  hS A hA

/-- Symmetric intersection form: if `S` is a `μ`-Sierpiński set and `μ A = 0`, then `A ∩ S` is
countable. -/
theorem IsSierpinskiSet.inter_countable_of_measure_zero' (hS : IsSierpinskiSet μ S)
    (hA : μ A = 0) : (A ∩ S).Countable :=
  inter_comm S A ▸ hS.inter_countable_of_measure_zero hA

/-- Heredity under subsets: every subset `S₁ ⊆ S₂` of a `μ`-Sierpiński set is `μ`-Sierpiński. -/
theorem IsSierpinskiSet.mono (hS : IsSierpinskiSet μ S₂) (hsub : S₁ ⊆ S₂) :
    IsSierpinskiSet μ S₁ :=
  fun B hB ↦ (hS B hB).mono (inter_subset_inter_left B hsub)

variable (μ) in
/-- The empty set is a Sierpiński set with respect to any measure `μ`. -/
theorem isSierpinskiSet_empty : IsSierpinskiSet μ (∅ : Set X) :=
  fun B _ ↦ by
    rw [empty_inter]
    exact countable_empty

variable (μ) in
/-- Every countable subset `S ⊆ X` is a Sierpiński set with respect to any measure `μ`. -/
theorem _root_.Set.Countable.isSierpinskiSet (hS : S.Countable) : IsSierpinskiSet μ S :=
  fun _ _ ↦ hS.mono inter_subset_left

variable (μ) in
/-- Every singleton `{x} ⊆ X` is a Sierpiński set with respect to any measure `μ`. -/
theorem isSierpinskiSet_singleton (x : X) : IsSierpinskiSet μ ({x} : Set X) :=
  (countable_singleton x).isSierpinskiSet μ

/-- The union of two `μ`-Sierpiński sets is a `μ`-Sierpiński set. -/
theorem IsSierpinskiSet.union (h₁ : IsSierpinskiSet μ S₁) (h₂ : IsSierpinskiSet μ S₂) :
    IsSierpinskiSet μ (S₁ ∪ S₂) := by
  intro B hB
  rw [union_inter_distrib_right]
  exact (h₁ B hB).union (h₂ B hB)

/-- A binary union `S₁ ∪ S₂` is `μ`-Sierpiński if and only if both `S₁` and `S₂` are. -/
theorem isSierpinskiSet_union_iff :
    IsSierpinskiSet μ (S₁ ∪ S₂) ↔ IsSierpinskiSet μ S₁ ∧ IsSierpinskiSet μ S₂ :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun ⟨h₁, h₂⟩ ↦ h₁.union h₂⟩

/-- Inserting a single element into a `μ`-Sierpiński set yields a `μ`-Sierpiński set. -/
theorem IsSierpinskiSet.insert (hS : IsSierpinskiSet μ S) (x : X) :
    IsSierpinskiSet μ (insert x S) :=
  insert_eq x S ▸ (isSierpinskiSet_singleton μ x).union hS

/-- Any countable indexed union of `μ`-Sierpiński sets is a `μ`-Sierpiński set. -/
theorem IsSierpinskiSet.iUnion {ι : Sort*} [Countable ι] {F : ι → Set X}
    (hF : ∀ i, IsSierpinskiSet μ (F i)) : IsSierpinskiSet μ (⋃ i, F i) := by
  intro B hB
  rw [iUnion_inter]
  exact countable_iUnion fun i ↦ hF i B hB

/-- Any countable bounded union of `μ`-Sierpiński sets is a `μ`-Sierpiński set. -/
theorem IsSierpinskiSet.biUnion {α : Type*} {I : Set α} (hI : I.Countable) {F : α → Set X}
    (hF : ∀ i ∈ I, IsSierpinskiSet μ (F i)) : IsSierpinskiSet μ (⋃ i ∈ I, F i) := by
  have : Countable I := hI.to_subtype
  rw [biUnion_eq_iUnion]
  exact IsSierpinskiSet.iUnion fun i : I ↦ hF i.val i.property

/-- The union `⋃₀ 𝒜` of a countable family `𝒜` of `μ`-Sierpiński sets is `μ`-Sierpiński. -/
theorem IsSierpinskiSet.sUnion {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Countable)
    (h : ∀ U ∈ 𝒜, IsSierpinskiSet μ U) : IsSierpinskiSet μ (⋃₀ 𝒜) :=
  sUnion_eq_biUnion ▸ IsSierpinskiSet.biUnion h𝒜 h

variable (T) in
/-- Intersecting a `μ`-Sierpiński set on the right with any subset yields a `μ`-Sierpiński set. -/
theorem IsSierpinskiSet.inter_left (hS : IsSierpinskiSet μ S) : IsSierpinskiSet μ (S ∩ T) :=
  hS.mono inter_subset_left

variable (T) in
/-- Intersecting any subset on the left with a `μ`-Sierpiński set yields a `μ`-Sierpiński set. -/
theorem IsSierpinskiSet.inter_right (hS : IsSierpinskiSet μ S) : IsSierpinskiSet μ (T ∩ S) :=
  hS.mono inter_subset_right

variable (T) in
/-- Set difference `S \ T` of a `μ`-Sierpiński set `S` is a `μ`-Sierpiński set. -/
theorem IsSierpinskiSet.sdiff (hS : IsSierpinskiSet μ S) : IsSierpinskiSet μ (S \ T) :=
  hS.mono sdiff_subset

/-- If `S \ T` is a `μ`-Sierpiński set and `S ∩ T` is countable, then `S` is `μ`-Sierpiński. -/
theorem IsSierpinskiSet.of_sdiff_countable (hST : IsSierpinskiSet μ (S \ T))
    (hcnt : (S ∩ T).Countable) : IsSierpinskiSet μ S :=
  sdiff_union_inter S T ▸ hST.union (hcnt.isSierpinskiSet μ)

/-- Every `μ`-null subset `A ⊆ S` of a `μ`-Sierpiński set `S` is countable. -/
theorem IsSierpinskiSet.countable_of_measure_zero_of_subset (hS : IsSierpinskiSet μ S)
    (hsub : A ⊆ S) (hA : μ A = 0) : A.Countable :=
  inter_eq_self_of_subset_right hsub ▸ hS A hA

/-- Every uncountable `μ`-Sierpiński set `S` has nonzero outer measure `μ S ≠ 0`. -/
theorem IsSierpinskiSet.measure_ne_zero_of_not_countable (hS : IsSierpinskiSet μ S)
    (hnc : ¬ S.Countable) : μ S ≠ 0 :=
  fun h0 ↦ hnc (hS.countable_of_measure_zero_of_subset Subset.rfl h0)

/-- Every uncountable `μ`-Sierpiński set `S` has strictly positive outer measure `0 < μ S`. -/
theorem IsSierpinskiSet.measure_pos_of_not_countable (hS : IsSierpinskiSet μ S)
    (hnc : ¬ S.Countable) : 0 < μ S :=
  pos_iff_ne_zero.mpr (hS.measure_ne_zero_of_not_countable hnc)

/-- If singletons have `μ`-measure zero, a subset `A ⊆ S` of a `μ`-Sierpiński set `S` satisfies
`μ A = 0` if and only if `A` is countable. -/
theorem IsSierpinskiSet.subset_measure_eq_zero_iff_countable [NullSingletonClass μ]
    (hS : IsSierpinskiSet μ S) (hsub : A ⊆ S) : μ A = 0 ↔ A.Countable :=
  ⟨hS.countable_of_measure_zero_of_subset hsub, fun hcnt ↦ hcnt.measure_zero μ⟩

/-- If singletons have `μ`-measure zero, a `μ`-Sierpiński set `S` satisfies `μ S = 0` if and only
if `S` is countable. -/
theorem IsSierpinskiSet.measure_eq_zero_iff_countable [NullSingletonClass μ]
    (hS : IsSierpinskiSet μ S) : μ S = 0 ↔ S.Countable :=
  hS.subset_measure_eq_zero_iff_countable Subset.rfl

/-- If every measurable subset `B ⊆ S` of an uncountable `μ`-Sierpiński set `S` is `μ`-null, then
`S` is not `μ`-null-measurable (`¬ NullMeasurableSet S μ`). -/
theorem IsSierpinskiSet.not_nullMeasurableSet_of_forall_measurable_subset_null
    (hS : IsSierpinskiSet μ S) (hnc : ¬ S.Countable)
    (hinner : ∀ B : Set X, MeasurableSet B → B ⊆ S → μ B = 0) : ¬ NullMeasurableSet S μ := by
  intro hSm
  obtain ⟨B, hBS, hBm, hdiff0⟩ := hSm.exists_measurable_subset_ae_eq
  have hS0 : μ S = 0 := by rw [← measure_congr hdiff0]; exact hinner B hBm hBS
  exact hS.measure_ne_zero_of_not_countable hnc hS0

/-- Contravariance under absolute continuity: if `μ₁ ≪ μ₂`, every `μ₁`-Sierpiński set is
`μ₂`-Sierpiński. -/
theorem IsSierpinskiSet.of_absolutelyContinuous (hS : IsSierpinskiSet μ₁ S) (hμ : μ₁ ≪ μ₂) :
    IsSierpinskiSet μ₂ S :=
  fun B hB ↦ hS B (hμ hB)

/-- Monotonicity in the measure: if `μ₁ ≤ μ₂`, every `μ₁`-Sierpiński set is `μ₂`-Sierpiński. -/
theorem IsSierpinskiSet.mono_measure (hS : IsSierpinskiSet μ₁ S) (hμ : μ₁ ≤ μ₂) :
    IsSierpinskiSet μ₂ S :=
  hS.of_absolutelyContinuous (Measure.AbsolutelyContinuous.mk fun B _ hB ↦
    nonpos_iff_eq_zero.mp ((hμ B).trans_eq hB))

/-- Mutually absolutely continuous measures determine the same Sierpiński sets. -/
theorem isSierpinskiSet_iff_of_absolutelyContinuous (h₁₂ : μ₁ ≪ μ₂) (h₂₁ : μ₂ ≪ μ₁) :
    IsSierpinskiSet μ₁ S ↔ IsSierpinskiSet μ₂ S :=
  ⟨fun h ↦ h.of_absolutelyContinuous h₁₂, fun h ↦ h.of_absolutelyContinuous h₂₁⟩

/-- Scaling a measure `μ` by a nonzero scalar `c ∈ (0, ∞]` preserves its Sierpiński sets. -/
theorem isSierpinskiSet_smul_measure_iff {c : ℝ≥0∞} (hc : c ≠ 0) :
    IsSierpinskiSet (c • μ) S ↔ IsSierpinskiSet μ S := by
  refine ⟨fun h B hB ↦ h B (by simp [hB]), fun h B hB ↦ h B ?_⟩
  simp only [smul_apply, smul_eq_mul, mul_eq_zero] at hB
  exact hB.resolve_left hc

/-- Every canonical uncountable `μ`-Sierpiński set has nonzero outer measure `μ S ≠ 0`. -/
theorem IsUncountableSierpinskiSet.measure_ne_zero (hS : IsUncountableSierpinskiSet μ S) :
    μ S ≠ 0 :=
  hS.2.measure_ne_zero_of_not_countable hS.1

/-- Every canonical uncountable `μ`-Sierpiński set has strictly positive outer measure `0 < μ S`. -/
theorem IsUncountableSierpinskiSet.measure_pos (hS : IsUncountableSierpinskiSet μ S) :
    0 < μ S :=
  hS.2.measure_pos_of_not_countable hS.1

/-- If every measurable subset `B ⊆ S` of a canonical uncountable `μ`-Sierpiński set `S` is
`μ`-null, then `S` is not `μ`-null-measurable. -/
theorem IsUncountableSierpinskiSet.not_nullMeasurableSet_of_forall_measurable_subset_null
    (hS : IsUncountableSierpinskiSet μ S)
    (hinner : ∀ B : Set X, MeasurableSet B → B ⊆ S → μ B = 0) : ¬ NullMeasurableSet S μ :=
  hS.2.not_nullMeasurableSet_of_forall_measurable_subset_null hS.1 hinner

/-- Contravariance of canonical uncountable Sierpiński sets under absolute continuity. -/
theorem IsUncountableSierpinskiSet.of_absolutelyContinuous
    (hS : IsUncountableSierpinskiSet μ₁ S) (hμ : μ₁ ≪ μ₂) :
    IsUncountableSierpinskiSet μ₂ S :=
  ⟨hS.1, hS.2.of_absolutelyContinuous hμ⟩

/-- Scaling a measure `μ` by a nonzero scalar `c ∈ (0, ∞]` preserves canonical uncountable
Sierpiński sets. -/
theorem isUncountableSierpinskiSet_smul_measure_iff {c : ℝ≥0∞} (hc : c ≠ 0) :
    IsUncountableSierpinskiSet (c • μ) S ↔ IsUncountableSierpinskiSet μ S :=
  and_congr_right fun _ ↦ isSierpinskiSet_smul_measure_iff hc

/-- Forward transfer under quasi-measure-preserving maps. -/
theorem IsSierpinskiSet.image_of_quasiMeasurePreserving {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f : X → Y} (hS : IsSierpinskiSet μ S)
    (hf : QuasiMeasurePreserving f μ ν) : IsSierpinskiSet ν (f '' S) := by
  intro B hB
  refine ((hS (f ⁻¹' B) (hf.preimage_null hB)).image f).mono ?_
  rintro y ⟨⟨x, hxS, rfl⟩, hfxB⟩
  exact ⟨x, ⟨hxS, hfxB⟩, rfl⟩

end DefinitionAndClosure

section MeasurableNullAndEquivTransfer

open Set MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {S : Set X} {T : Set Y}

/-- Measurable-hull characterization: `S` is `μ`-Sierpiński iff `S ∩ A` is countable for every
measurable set `A` with `μ A = 0`. -/
theorem isSierpinskiSet_iff_measurableSet :
    IsSierpinskiSet μ S ↔ ∀ A : Set X, MeasurableSet A → μ A = 0 → (S ∩ A).Countable := by
  refine ⟨fun h A _ hA ↦ h A hA, fun h A hA ↦ ?_⟩
  obtain ⟨B, hAB, hBm, hB0⟩ := exists_measurable_superset_of_null hA
  exact (h B hBm hB0).mono (inter_subset_inter_right S hAB)

/-- Measurable-hull characterization of canonical uncountable `μ`-Sierpiński sets. -/
theorem isUncountableSierpinskiSet_iff_measurableSet :
    IsUncountableSierpinskiSet μ S ↔
      ¬ S.Countable ∧ ∀ A : Set X, MeasurableSet A → μ A = 0 → (S ∩ A).Countable :=
  and_congr_right fun _ ↦ isSierpinskiSet_iff_measurableSet

/-- Null-measurable characterization: `S` is `μ`-Sierpiński iff `S ∩ A` is countable for every
`μ`-null-measurable set `A` with `μ A = 0`. -/
theorem isSierpinskiSet_iff_nullMeasurableSet :
    IsSierpinskiSet μ S ↔
      ∀ A : Set X, NullMeasurableSet A μ → μ A = 0 → (S ∩ A).Countable :=
  ⟨fun h A _ hA ↦ h A hA, fun h ↦
    isSierpinskiSet_iff_measurableSet.mpr fun A hAm hA ↦ h A hAm.nullMeasurableSet hA⟩

/-- Three-way `TFAE` equivalence between outer-null, null-measurable, and measurable tests for
`Descriptive.IsSierpinskiSet`. -/
theorem isSierpinskiSet_tfae :
    [IsSierpinskiSet μ S,
      ∀ A : Set X, NullMeasurableSet A μ → μ A = 0 → (S ∩ A).Countable,
      ∀ A : Set X, MeasurableSet A → μ A = 0 → (S ∩ A).Countable].TFAE := by
  tfae_have 1 ↔ 2 := isSierpinskiSet_iff_nullMeasurableSet
  tfae_have 1 ↔ 3 := isSierpinskiSet_iff_measurableSet
  tfae_finish

/-- Forward transfer under measure-preserving maps. -/
theorem IsSierpinskiSet.image_of_measurePreserving {f : X → Y} (hS : IsSierpinskiSet μ S)
    (hf : MeasurePreserving f μ ν) : IsSierpinskiSet ν (f '' S) :=
  hS.image_of_quasiMeasurePreserving hf.quasiMeasurePreserving

/-- Preimage transfer across a Borel/measurable equivalence `e : X ≃ᵐ Y` whose inverse is
quasi-measure-preserving. -/
theorem IsSierpinskiSet.preimage_measurableEquiv_of_quasiMeasurePreserving
    (hT : IsSierpinskiSet ν T) (e : X ≃ᵐ Y)
    (he : QuasiMeasurePreserving e.symm ν μ) : IsSierpinskiSet μ (e ⁻¹' T) :=
  MeasurableEquiv.image_symm e T ▸ hT.image_of_quasiMeasurePreserving he

/-- Image equivalence across a Borel/measurable isomorphism `e : X ≃ᵐ Y` when both `e` and
`e.symm` are quasi-measure-preserving. -/
theorem isSierpinskiSet_measurableEquiv_image_iff (e : X ≃ᵐ Y)
    (he₁ : QuasiMeasurePreserving e μ ν)
    (he₂ : QuasiMeasurePreserving e.symm ν μ) :
    IsSierpinskiSet ν (e '' S) ↔ IsSierpinskiSet μ S :=
  ⟨fun h ↦ preimage_image_eq S e.injective ▸
      h.preimage_measurableEquiv_of_quasiMeasurePreserving e he₂,
    fun h ↦ h.image_of_quasiMeasurePreserving he₁⟩

/-- Preimage equivalence across a Borel/measurable isomorphism `e : X ≃ᵐ Y` when both `e` and
`e.symm` are quasi-measure-preserving. -/
theorem isSierpinskiSet_measurableEquiv_preimage_iff (e : X ≃ᵐ Y)
    (he₁ : QuasiMeasurePreserving e μ ν)
    (he₂ : QuasiMeasurePreserving e.symm ν μ) :
    IsSierpinskiSet μ (e ⁻¹' T) ↔ IsSierpinskiSet ν T :=
  MeasurableEquiv.image_symm e T ▸ isSierpinskiSet_measurableEquiv_image_iff e.symm he₂ he₁

/-- Pushforward invariance under any Borel/measurable isomorphism `e : X ≃ᵐ Y`. -/
theorem isSierpinskiSet_map_measurableEquiv_image_iff (e : X ≃ᵐ Y) :
    IsSierpinskiSet (μ.map e) (e '' S) ↔ IsSierpinskiSet μ S := by
  have hmp : MeasurePreserving e μ (μ.map e) := ⟨e.measurable, rfl⟩
  exact isSierpinskiSet_measurableEquiv_image_iff e
    hmp.quasiMeasurePreserving (hmp.symm e).quasiMeasurePreserving

/-- Image invariance under a measure-preserving Borel isomorphism `e : X ≃ᵐ Y`. -/
theorem _root_.MeasureTheory.MeasurePreserving.isSierpinskiSet_measurableEquiv_image_iff
    {e : X ≃ᵐ Y} (he : MeasurePreserving e μ ν) :
    IsSierpinskiSet ν (e '' S) ↔ IsSierpinskiSet μ S :=
  Descriptive.isSierpinskiSet_measurableEquiv_image_iff e
    he.quasiMeasurePreserving (he.symm e).quasiMeasurePreserving

/-- Preimage invariance under a measure-preserving Borel isomorphism `e : X ≃ᵐ Y`. -/
theorem _root_.MeasureTheory.MeasurePreserving.isSierpinskiSet_measurableEquiv_preimage_iff
    {e : X ≃ᵐ Y} (he : MeasurePreserving e μ ν) :
    IsSierpinskiSet μ (e ⁻¹' T) ↔ IsSierpinskiSet ν T :=
  Descriptive.isSierpinskiSet_measurableEquiv_preimage_iff e
    he.quasiMeasurePreserving (he.symm e).quasiMeasurePreserving

end MeasurableNullAndEquivTransfer

section AdditiveGroupInvariance

open MeasureTheory

variable {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd G] {μ : Measure G}

/-- Right-translation preservation of Sierpiński sets under a right-invariant measure. -/
theorem IsSierpinskiSet.image_add_right [μ.IsAddRightInvariant] {S : Set G}
    (hS : IsSierpinskiSet μ S) (c : G) : IsSierpinskiSet μ ((· + c) '' S) :=
  hS.image_of_measurePreserving (measurePreserving_add_right μ c)

/-- Right-translation equivalence for Sierpiński sets under a right-invariant measure. -/
theorem isSierpinskiSet_image_add_right_iff [μ.IsAddRightInvariant] (S : Set G) (c : G) :
    IsSierpinskiSet μ ((· + c) '' S) ↔ IsSierpinskiSet μ S :=
  ⟨fun h ↦ by
      have himg := h.image_add_right (-c)
      have heq : (· + -c) '' ((· + c) '' S) = S := by ext x; simp
      rwa [heq] at himg,
    fun h ↦ h.image_add_right c⟩

/-- Right-translation preimage equivalence for Sierpiński sets under a right-invariant measure. -/
theorem isSierpinskiSet_preimage_add_right_iff [μ.IsAddRightInvariant] (S : Set G) (c : G) :
    IsSierpinskiSet μ ((· + c) ⁻¹' S) ↔ IsSierpinskiSet μ S := by
  have heq : (· + c) ⁻¹' S = (· + -c) '' S := by ext x; simp
  rw [heq, isSierpinskiSet_image_add_right_iff]

/-- Left-translation preservation of Sierpiński sets under a left-invariant measure. -/
theorem IsSierpinskiSet.image_add_left [μ.IsAddLeftInvariant] {S : Set G}
    (hS : IsSierpinskiSet μ S) (c : G) : IsSierpinskiSet μ ((c + ·) '' S) :=
  hS.image_of_measurePreserving (measurePreserving_add_left μ c)

/-- Left-translation equivalence for Sierpiński sets under a left-invariant measure. -/
theorem isSierpinskiSet_image_add_left_iff [μ.IsAddLeftInvariant] (S : Set G) (c : G) :
    IsSierpinskiSet μ ((c + ·) '' S) ↔ IsSierpinskiSet μ S :=
  ⟨fun h ↦ by
      have himg := h.image_add_left (-c)
      have heq : (-c + ·) '' ((c + ·) '' S) = S := by ext x; simp
      rwa [heq] at himg,
    fun h ↦ h.image_add_left c⟩

/-- Left-translation preimage equivalence for Sierpiński sets under a left-invariant measure. -/
theorem isSierpinskiSet_preimage_add_left_iff [μ.IsAddLeftInvariant] (S : Set G) (c : G) :
    IsSierpinskiSet μ ((c + ·) ⁻¹' S) ↔ IsSierpinskiSet μ S := by
  have heq : (c + ·) ⁻¹' S = (-c + ·) '' S := by ext x; simp
  rw [heq, isSierpinskiSet_image_add_left_iff]

end AdditiveGroupInvariance

section PerfectNullObstruction

open Set MeasureTheory Cardinal

universe u

variable {X : Type u} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] {μ : Measure X}
  {S P F : Set X}

/-- In a complete metric space `X`, no `μ`-Sierpiński set `S` can contain a nonempty perfect
`μ`-null subset `P ⊆ X`. -/
theorem IsSierpinskiSet.not_subset_of_perfect_nonempty_measure_zero (hS : IsSierpinskiSet μ S)
    (hP : Perfect P) (hne : P.Nonempty) (hP0 : μ P = 0) : ¬ (P ⊆ S) :=
  fun hsub ↦ not_countable_of_perfect_nonempty hP hne
    (hS.countable_of_measure_zero_of_subset hsub hP0)

/-- Any subset `S` of a complete metric space containing a nonempty perfect `μ`-null subset is not
a `μ`-Sierpiński set. -/
theorem not_isSierpinskiSet_of_perfect_nonempty_measure_zero_subset (hP : Perfect P)
    (hne : P.Nonempty) (hP0 : μ P = 0) (hsub : P ⊆ S) : ¬ IsSierpinskiSet μ S :=
  fun hS ↦ hS.not_subset_of_perfect_nonempty_measure_zero hP hne hP0 hsub

/-- In a complete metric space `X`, for every `μ`-Sierpiński set `S` and nonempty perfect `μ`-null
subset `P ⊆ X`, `#(P \ S) ≥ 𝔠`. -/
theorem IsSierpinskiSet.continuum_le_card_sdiff_of_perfect_nonempty_measure_zero
    (hS : IsSierpinskiSet μ S) (hP : Perfect P) (hne : P.Nonempty) (hP0 : μ P = 0) :
    𝔠 ≤ #(P \ S : Set X) := by
  by_contra! hlt
  have hcnt : #(P ∩ S : Set X) < 𝔠 :=
    (hS.inter_countable_of_measure_zero' hP0).le_aleph0.trans_lt Cardinal.aleph0_lt_continuum
  have hP_lt : #P < 𝔠 := by
    calc
      #P = #(P ∩ S ∪ P \ S : Set X) := by rw [inter_union_sdiff]
      _ ≤ #(P ∩ S : Set X) + #(P \ S : Set X) := Cardinal.mk_union_le _ _
      _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hcnt hlt
  exact not_lt_of_ge (hP.continuum_le_mk hne) hP_lt

/-- In a complete metric space `X`, `P \ S` is uncountable for every `μ`-Sierpiński set `S` and
nonempty perfect `μ`-null set `P`. -/
theorem IsSierpinskiSet.not_countable_sdiff_of_perfect_nonempty_measure_zero
    (hS : IsSierpinskiSet μ S) (hP : Perfect P) (hne : P.Nonempty) (hP0 : μ P = 0) :
    ¬ (P \ S).Countable :=
  fun hcnt ↦ not_lt_of_ge
    (hS.continuum_le_card_sdiff_of_perfect_nonempty_measure_zero hP hne hP0)
    (hcnt.le_aleph0.trans_lt Cardinal.aleph0_lt_continuum)

/-- In a second-countable complete metric space `X`, for every `μ`-Sierpiński set `S` and
uncountable closed `μ`-null subset `F ⊆ X`, `#(F \ S) ≥ 𝔠`. -/
theorem IsSierpinskiSet.continuum_le_card_sdiff_of_isClosed_not_countable_measure_zero
    [SecondCountableTopology X] (hS : IsSierpinskiSet μ S) (hF : IsClosed F)
    (hnc : ¬ F.Countable) (hF0 : μ F = 0) : 𝔠 ≤ #(F \ S : Set X) := by
  obtain ⟨Q, hQ, hne, hQF⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable hF hnc
  exact (hS.continuum_le_card_sdiff_of_perfect_nonempty_measure_zero hQ hne
    (measure_mono_null hQF hF0)).trans (Cardinal.mk_le_mk_of_subset (sdiff_subset_sdiff_left hQF))

/-- In a second-countable complete metric space `X`, no `μ`-Sierpiński set `S` can contain an
uncountable closed `μ`-null subset `F ⊆ X`. -/
theorem IsSierpinskiSet.not_subset_of_isClosed_not_countable_measure_zero
    [SecondCountableTopology X] (hS : IsSierpinskiSet μ S) (hF : IsClosed F)
    (hnc : ¬ F.Countable) (hF0 : μ F = 0) : ¬ (F ⊆ S) := by
  intro hsub
  obtain ⟨Q, hQ, hne, hQF⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable hF hnc
  exact hS.not_subset_of_perfect_nonempty_measure_zero hQ hne
    (measure_mono_null hQF hF0) (hQF.trans hsub)

end PerfectNullObstruction

section RealAndCantorObstruction

open Set MeasureTheory Filter Cardinal
open scoped ENNReal Topology

/-- Right-translation invariance of Lebesgue Sierpiński sets on `ℝ`. -/
theorem isSierpinskiSet_volume_image_add_right_iff (S : Set ℝ) (c : ℝ) :
    IsSierpinskiSet volume ((· + c) '' S) ↔ IsSierpinskiSet volume S :=
  isSierpinskiSet_image_add_right_iff S c

/-- Left-translation invariance of Lebesgue Sierpiński sets on `ℝ`. -/
theorem isSierpinskiSet_volume_image_add_left_iff (S : Set ℝ) (c : ℝ) :
    IsSierpinskiSet volume ((c + ·) '' S) ↔ IsSierpinskiSet volume S :=
  isSierpinskiSet_image_add_left_iff S c

/-- Nonzero dilation invariance of Lebesgue Sierpiński sets on `ℝ`. -/
theorem isSierpinskiSet_volume_image_mul_left_iff {a : ℝ} (ha : a ≠ 0) (S : Set ℝ) :
    IsSierpinskiSet volume ((a * ·) '' S) ↔ IsSierpinskiSet volume S := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ a ha).toMeasurableEquiv
  have he : (e : ℝ → ℝ) = (a * ·) := rfl
  have hc : ENNReal.ofReal |a⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero ha))).ne'
  rw [← isSierpinskiSet_smul_measure_iff (c := ENNReal.ofReal |a⁻¹|) hc,
    ← Real.map_volume_mul_left ha, ← he]
  exact isSierpinskiSet_map_measurableEquiv_image_iff e

/-- Nonzero affine invariance of Lebesgue Sierpiński sets on `ℝ`: for `a ≠ 0` and `b : ℝ`,
`a • S + b` is a Lebesgue Sierpiński set if and only if `S` is. -/
theorem isSierpinskiSet_volume_image_affine_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ) (S : Set ℝ) :
    IsSierpinskiSet volume ((fun x ↦ a * x + b) '' S) ↔ IsSierpinskiSet volume S := by
  have heq : (fun x ↦ a * x + b) '' S = (· + b) '' ((a * ·) '' S) := by ext y; simp [image_image]
  rw [heq, isSierpinskiSet_volume_image_add_right_iff,
    isSierpinskiSet_volume_image_mul_left_iff ha]

/-- The ternary Cantor set `cantorSet` is nonempty. -/
private lemma cantorSet_nonempty : cantorSet.Nonempty :=
  ⟨0, zero_mem_cantorSet⟩

/-- The ternary Cantor set `cantorSet` is a perfect subset of `ℝ`. -/
private lemma perfect_cantorSet : Perfect cantorSet := by
  refine ⟨isClosed_cantorSet, preperfect_iff_nhds.mpr fun x hx U hU ↦ ?_⟩
  let x' : cantorSet := ⟨x, hx⟩
  let f : ℕ → Bool := cantorSetHomeomorphNatToBool x'
  let g : ℕ → (ℕ → Bool) := fun n ↦ Function.update f n (!f n)
  have hg_tendsto : Tendsto g atTop (𝓝 f) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩)
    exact (Function.update_of_ne (Nat.ne_of_lt hn) (!f n) f).symm
  have hcont : Continuous (fun z : ℕ → Bool ↦ (cantorSetHomeomorphNatToBool.symm z : ℝ)) :=
    continuous_subtypeVal.comp cantorSetHomeomorphNatToBool.symm.continuous
  have hx_eq : (cantorSetHomeomorphNatToBool.symm f : ℝ) = x := by simp [f, x']
  have hmem : ∀ᶠ n in atTop, (cantorSetHomeomorphNatToBool.symm (g n) : ℝ) ∈ U :=
    ((hcont.tendsto f).comp hg_tendsto).eventually (hx_eq.symm ▸ hU)
  obtain ⟨n, hnU⟩ := hmem.exists
  refine ⟨(cantorSetHomeomorphNatToBool.symm (g n) : ℝ),
    ⟨hnU, (cantorSetHomeomorphNatToBool.symm (g n)).property⟩, fun heq ↦ ?_⟩
  have hgn : g n = f :=
    cantorSetHomeomorphNatToBool.symm.injective (Subtype.ext (heq.trans hx_eq.symm))
  have hfn : g n n = f n := congrFun hgn n
  simp [g] at hfn

/-- The ternary Cantor set `cantorSet` is not a Lebesgue Sierpiński set on `ℝ`. -/
theorem not_isSierpinskiSet_cantorSet : ¬ IsSierpinskiSet volume cantorSet :=
  fun hS ↦ hS.measure_ne_zero_of_not_countable not_countable_cantorSet TauCeti.volume_cantorSet

/-- The closed unit interval `[0, 1] ⊆ ℝ` is not a Lebesgue Sierpiński set. -/
theorem not_isSierpinskiSet_Icc_zero_one : ¬ IsSierpinskiSet volume (Icc (0 : ℝ) 1) :=
  not_isSierpinskiSet_of_perfect_nonempty_measure_zero_subset
    perfect_cantorSet cantorSet_nonempty TauCeti.volume_cantorSet cantorSet_subset_unitInterval

/-- For any Lebesgue Sierpiński set `S ⊆ ℝ`, `#(cantorSet \ S) = 𝔠`. -/
theorem IsSierpinskiSet.card_cantorSet_sdiff_eq_continuum {S : Set ℝ}
    (hS : IsSierpinskiSet volume S) : #(cantorSet \ S : Set ℝ) = 𝔠 :=
  le_antisymm ((Cardinal.mk_le_mk_of_subset sdiff_subset).trans_eq card_cantorSet)
    (hS.continuum_le_card_sdiff_of_perfect_nonempty_measure_zero perfect_cantorSet
      cantorSet_nonempty TauCeti.volume_cantorSet)

/-- No nondegenerate closed interval `[a, b] ⊆ ℝ` (`a < b`) is a Lebesgue Sierpiński set. -/
theorem not_isSierpinskiSet_Icc_of_lt {a b : ℝ} (hab : a < b) :
    ¬ IsSierpinskiSet volume (Icc a b) := by
  intro hS
  have hsub : (fun x : ℝ ↦ (b - a) * x + a) '' Icc (0 : ℝ) 1 ⊆ Icc a b := by
    rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  have himg : IsSierpinskiSet volume ((fun x : ℝ ↦ (b - a) * x + a) '' Icc (0 : ℝ) 1) :=
    hS.mono hsub
  rw [isSierpinskiSet_volume_image_affine_iff (sub_ne_zero.mpr hab.ne') a] at himg
  exact not_isSierpinskiSet_Icc_zero_one himg

/-- No nonempty open subset `U ⊆ ℝ` is a Lebesgue Sierpiński set. -/
theorem not_isSierpinskiSet_of_isOpen_nonempty {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ IsSierpinskiSet volume U := by
  intro hS
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  have hsub : Icc (x - r / 2) (x + r / 2) ⊆ U := by
    intro y ⟨hy1, hy2⟩
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact not_isSierpinskiSet_Icc_of_lt (by linarith : x - r / 2 < x + r / 2) (hS.mono hsub)

/-- Every Lebesgue Sierpiński set `S ⊆ ℝ` has empty interior. -/
theorem IsSierpinskiSet.interior_eq_empty_real {S : Set ℝ} (hS : IsSierpinskiSet volume S) :
    interior S = ∅ := by
  by_contra! hne
  exact not_isSierpinskiSet_of_isOpen_nonempty isOpen_interior hne (hS.mono interior_subset)

/-- The complement `Sᶜ` of any Lebesgue Sierpiński set `S ⊆ ℝ` is dense in `ℝ`. -/
theorem IsSierpinskiSet.dense_compl_real {S : Set ℝ} (hS : IsSierpinskiSet volume S) :
    Dense Sᶜ := by
  rw [dense_iff_closure_eq, closure_compl, hS.interior_eq_empty_real, compl_empty]

/-- The full real line `ℝ` is not a Lebesgue Sierpiński set. -/
theorem not_isSierpinskiSet_univ_real : ¬ IsSierpinskiSet volume (univ : Set ℝ) :=
  not_isSierpinskiSet_of_isOpen_nonempty isOpen_univ univ_nonempty

/-- The set `ℚ ⊆ ℝ` of rational numbers is an infinite Lebesgue Sierpiński set. -/
theorem isSierpinskiSet_range_ratCast :
    IsSierpinskiSet volume (range ((↑) : ℚ → ℝ)) :=
  (countable_range ((↑) : ℚ → ℝ)).isSierpinskiSet volume

/-- Positive `[Nontrivial]` witness for `Descriptive.IsSierpinskiSet` on `(ℝ, volume)`. -/
theorem exists_nontrivial_isSierpinskiSet :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : Nontrivial X)
      (μ : Measure X) (_ : NeZero μ) (S : Set X) (_ : Infinite S),
      IsSierpinskiSet μ S :=
  ⟨ℝ, inferInstance, inferInstance, volume, inferInstance, range ((↑) : ℚ → ℝ),
    (infinite_range_of_injective Rat.cast_injective).to_subtype, isSierpinskiSet_range_ratCast⟩

/-- Negative `[Nontrivial]` witness for `Descriptive.IsSierpinskiSet` on `(ℝ, volume)`. -/
theorem exists_nontrivial_not_isSierpinskiSet :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : Nontrivial X)
      (μ : Measure X) (_ : NeZero μ) (S : Set X) (_ : Infinite S),
      ¬ IsSierpinskiSet μ S :=
  ⟨ℝ, inferInstance, inferInstance, volume, inferInstance,
    univ, infinite_univ.to_subtype, not_isSierpinskiSet_univ_real⟩

/-- Every Bernstein set `S ⊆ ℝ` fails to be a Lebesgue Sierpiński set (`¬ IsSierpinskiSet volume S`)
since `cantorSet \ (cantorSet ∩ S)` is an uncountable Borel subset of `ℝ` disjoint from `S`, whose
embedded Cantor copy would be a compact uncountable closed set missing `S`. -/
theorem IsBernsteinSet.not_isSierpinskiSet_volume {S : Set ℝ} (hB : IsBernsteinSet S) :
    ¬ IsSierpinskiSet volume S := by
  intro hS
  have hcnt : (cantorSet ∩ S).Countable :=
    hS.inter_countable_of_measure_zero' TauCeti.volume_cantorSet
  have hdiff_eq : cantorSet \ S = cantorSet \ (cantorSet ∩ S) := sdiff_self_inter.symm
  have hmeas : MeasurableSet (cantorSet \ S) :=
    hdiff_eq ▸ isClosed_cantorSet.measurableSet.diff hcnt.measurableSet
  have hnc : ¬ (cantorSet \ S).Countable :=
    hS.not_countable_sdiff_of_perfect_nonempty_measure_zero perfect_cantorSet
      cantorSet_nonempty TauCeti.volume_cantorSet
  obtain ⟨f, hfs, hf_cont, hf_inj⟩ := hmeas.exists_nat_bool_injection_of_not_countable hnc
  have hF_closed : IsClosed (range f) := (isCompact_range hf_cont).isClosed
  have hF_nc : ¬ (range f).Countable := fun hrc ↦ by
    have hnb : (univ : Set (ℕ → Bool)).Countable :=
      (mapsTo_image f univ).countable_of_injOn hf_inj.injOn (by simpa using hrc)
    have hle : #(ℕ → Bool) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hnb)
    have hc : #(ℕ → Bool) = 𝔠 := by simp [Cardinal.two_power_aleph0]
    exact not_lt_of_ge hle (hc ▸ Cardinal.aleph0_lt_continuum)
  obtain ⟨x, hxr, hxS⟩ := hB.inter_nonempty hF_closed hF_nc
  exact (hfs hxr).2 hxS

end RealAndCantorObstruction

end Descriptive
