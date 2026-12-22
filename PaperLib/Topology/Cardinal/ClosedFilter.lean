module

public import PaperLib.Topology.Cardinal.Defs
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Order.Basic

import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Topology
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Closed Filters, $\omega_1$-Relation Sequences, and Countable-Tightness Subspaces

This module develops closed filters and free closed filters (`TopologicalSpace.IsClosedFilter`,
`TopologicalSpace.IsFreeClosedFilter`), closed-filter bases and generated closed filters
(`TopologicalSpace.IsClosedFilterBase`, `TopologicalSpace.closedFilterOfBase`), $\mathcal{F}$-small
sets and $\mathcal{F}$-small-valued binary relations (`TopologicalSpace.IsFilterSmall`,
`TopologicalSpace.relSlice`, `TopologicalSpace.IsFilterSmallValued`), and injective increasing
$\omega_1$-sequences (`TopologicalSpace.IsIncreasingOmegaOneSeq`). It also establishes initial
segment countability and countable boundedness in $\omega_1$, the closed-set characterization of
`TopologicalSpace.IsCountablyTight`, countable compactness of countably closed subspaces of compact
spaces, the order-topological witness `TopologicalSpace.OrdinalOmegaOne` on $\omega_1$, and
sharpness counterexamples on countable spaces and free-ultrafilter extensions of $\mathbb{N}$.

All results in this module hold under standard Lean axioms.

## Main declarations

- `TopologicalSpace.IsClosedFilter`, `TopologicalSpace.IsFreeClosedFilter`,
  `TopologicalSpace.IsClosedFilterBase`, `TopologicalSpace.closedFilterOfBase`,
  `TopologicalSpace.not_isFreeClosedFilter_of_compactSpace`: closed filters, closed-filter bases,
  and the finite-intersection obstruction to free closed filters on compact spaces.
- `TopologicalSpace.IsFilterSmall`, `TopologicalSpace.relSlice`,
  `TopologicalSpace.IsFilterSmallValued`, `TopologicalSpace.IsIncreasingOmegaOneSeq`:
  $\mathcal{F}$-small sets, vertical relation slices, and increasing $\omega_1$-sequences.
- `TopologicalSpace.succ_lt_omega_one`, `TopologicalSpace.countable_Iio_omega_one`,
  `TopologicalSpace.countable_Iic_omega_one`, `TopologicalSpace.exists_lt_omega_one_of_countable`,
  `TopologicalSpace.exists_upperBound_omega_one_of_countable`,
  `TopologicalSpace.isCountablyTight_iff_forall_isClosed_of_countable_closure_subset`,
  `TopologicalSpace.isCountablyCompact_of_countable_closure_subset`,
  `TopologicalSpace.countablyCompactSpace_subtype_of_countable_closure_subset`,
  `TopologicalSpace.isCountablyTight_of_countable`,
  `TopologicalSpace.isCountablyTight_of_sequentialSpace`,
  `TopologicalSpace.isCountablyTightFor_of_sequentialSpace`: cofinality of $\omega_1$,
  countable-tightness characterizations, and countably compact subspaces of compact spaces.
- `TopologicalSpace.OrdinalOmegaOne`, `TopologicalSpace.ordinalOmegaOneTailFilter`,
  `TopologicalSpace.isFreeClosedFilter_ordinalOmegaOneTailFilter`,
  `TopologicalSpace.isIncreasingOmegaOneSeq_ordinalOmegaOne`,
  `TopologicalSpace.not_exists_isIncreasingOmegaOneSeq_of_countable`,
  `TopologicalSpace.not_exists_isIncreasingOmegaOneSeq_univ`,
  `TopologicalSpace.ultrafilterOptionTopology`,
  `TopologicalSpace.t2Space_ultrafilterOptionTopology`,
  `TopologicalSpace.isCountablyTight_ultrafilterOptionTopology`,
  `TopologicalSpace.not_compactSpace_ultrafilterOptionTopology`,
  `TopologicalSpace.not_sequentialSpace_ultrafilterOptionTopology`: under standard Lean axioms
  $\omega_1$ model
  and hypothesis-sharpness counterexamples.

## References

* Gonzalo Martínez-Cervantes, Alejandro Poveda, *On the property (C) of Corson and other
  sequential properties of Banach Spaces*, arXiv:2303.02122 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace TopologicalSpace

open Set Filter Topology

universe u

section ClosedFilters

/-- A family $\mathcal{F}$ of subsets of a topological space $T$ is a *closed filter* if it is
nonempty, omits $\emptyset$, consists of closed subsets, is closed under binary intersections, and
is upward closed among closed subsets of $T$. -/
def IsClosedFilter {T : Type*} [TopologicalSpace T] (ℱ : Set (Set T)) : Prop :=
  ℱ.Nonempty ∧ ∅ ∉ ℱ ∧ (∀ F ∈ ℱ, IsClosed F) ∧
    (∀ ⦃F₁⦄, F₁ ∈ ℱ → ∀ ⦃F₂⦄, F₂ ∈ ℱ → F₁ ∩ F₂ ∈ ℱ) ∧
    (∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃G : Set T⦄, IsClosed G → F ⊆ G → G ∈ ℱ)

theorem isClosedFilter_def {T : Type*} [TopologicalSpace T] (ℱ : Set (Set T)) :
    IsClosedFilter ℱ =
      (ℱ.Nonempty ∧ ∅ ∉ ℱ ∧ (∀ F ∈ ℱ, IsClosed F) ∧
        (∀ ⦃F₁⦄, F₁ ∈ ℱ → ∀ ⦃F₂⦄, F₂ ∈ ℱ → F₁ ∩ F₂ ∈ ℱ) ∧
        (∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃G : Set T⦄, IsClosed G → F ⊆ G → G ∈ ℱ)) := by
  rfl

@[simp, grind =]
theorem isClosedFilter_iff {T : Type*} [TopologicalSpace T] {ℱ : Set (Set T)} :
    IsClosedFilter ℱ ↔
      ℱ.Nonempty ∧ ∅ ∉ ℱ ∧ (∀ F ∈ ℱ, IsClosed F) ∧
        (∀ ⦃F₁⦄, F₁ ∈ ℱ → ∀ ⦃F₂⦄, F₂ ∈ ℱ → F₁ ∩ F₂ ∈ ℱ) ∧
        (∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃G : Set T⦄, IsClosed G → F ⊆ G → G ∈ ℱ) := by
  rfl

/-- Every closed filter is nonempty as a family of sets. -/
theorem IsClosedFilter.nonempty {T : Type*} [TopologicalSpace T] {ℱ : Set (Set T)}
    (hℱ : IsClosedFilter ℱ) : ℱ.Nonempty :=
  hℱ.1

/-- The empty set does not belong to a closed filter. -/
theorem IsClosedFilter.empty_notMem {T : Type*} [TopologicalSpace T] {ℱ : Set (Set T)}
    (hℱ : IsClosedFilter ℱ) : ∅ ∉ ℱ :=
  hℱ.2.1

/-- Every member of a closed filter is closed. -/
theorem IsClosedFilter.isClosed {T : Type*} [TopologicalSpace T] {ℱ : Set (Set T)}
    (hℱ : IsClosedFilter ℱ) {F : Set T} (hF : F ∈ ℱ) : IsClosed F :=
  hℱ.2.2.1 F hF

/-- Closed filters are closed under binary intersections. -/
theorem IsClosedFilter.inter_mem {T : Type*} [TopologicalSpace T] {ℱ : Set (Set T)}
    (hℱ : IsClosedFilter ℱ) {F₁ F₂ : Set T} (h₁ : F₁ ∈ ℱ) (h₂ : F₂ ∈ ℱ) : F₁ ∩ F₂ ∈ ℱ :=
  hℱ.2.2.2.1 h₁ h₂

/-- Closed filters are upward closed among closed subsets. -/
theorem IsClosedFilter.superset_mem {T : Type*} [TopologicalSpace T] {ℱ : Set (Set T)}
    (hℱ : IsClosedFilter ℱ) {F G : Set T} (hF : F ∈ ℱ) (hG : IsClosed G) (hsub : F ⊆ G) :
    G ∈ ℱ :=
  hℱ.2.2.2.2 hF hG hsub

/-- Every member of a closed filter is a nonempty subset of $T$. -/
theorem IsClosedFilter.nonempty_of_mem {T : Type*} [TopologicalSpace T] {ℱ : Set (Set T)}
    (hℱ : IsClosedFilter ℱ) {F : Set T} (hF : F ∈ ℱ) : F.Nonempty :=
  ne_empty_iff_nonempty.mp fun h0 ↦ hℱ.empty_notMem (h0 ▸ hF)

/-- The whole space belongs to every closed filter. -/
theorem IsClosedFilter.univ_mem {T : Type*} [TopologicalSpace T] {ℱ : Set (Set T)}
    (hℱ : IsClosedFilter ℱ) : Set.univ ∈ ℱ := by
  obtain ⟨F, hF⟩ := hℱ.nonempty
  exact hℱ.superset_mem hF isClosed_univ (subset_univ F)

/-- A *free closed filter* on $T$ is a closed filter whose intersection $\bigcap \mathcal{F}$ is
empty. -/
def IsFreeClosedFilter {T : Type*} [TopologicalSpace T] (ℱ : Set (Set T)) : Prop :=
  IsClosedFilter ℱ ∧ ⋂₀ ℱ = ∅

theorem isFreeClosedFilter_def {T : Type*} [TopologicalSpace T] (ℱ : Set (Set T)) :
    IsFreeClosedFilter ℱ = (IsClosedFilter ℱ ∧ ⋂₀ ℱ = ∅) := by
  rfl

@[simp, grind =]
theorem isFreeClosedFilter_iff {T : Type*} [TopologicalSpace T] {ℱ : Set (Set T)} :
    IsFreeClosedFilter ℱ ↔ IsClosedFilter ℱ ∧ ⋂₀ ℱ = ∅ := by
  rfl

/-- Every free closed filter is a closed filter. -/
theorem IsFreeClosedFilter.isClosedFilter {T : Type*} [TopologicalSpace T] {ℱ : Set (Set T)}
    (hℱ : IsFreeClosedFilter ℱ) : IsClosedFilter ℱ :=
  hℱ.1

/-- The intersection of all members of a free closed filter is empty. -/
theorem IsFreeClosedFilter.sInter_eq_empty {T : Type*} [TopologicalSpace T] {ℱ : Set (Set T)}
    (hℱ : IsFreeClosedFilter ℱ) : ⋂₀ ℱ = ∅ :=
  hℱ.2

/-- A *closed-filter base* on $T$ is a nonempty family of nonempty closed subsets directed downward
under inclusion. -/
def IsClosedFilterBase {T : Type*} [TopologicalSpace T] (ℬ : Set (Set T)) : Prop :=
  ℬ.Nonempty ∧ ∅ ∉ ℬ ∧ (∀ B ∈ ℬ, IsClosed B) ∧
    (∀ ⦃B₁⦄, B₁ ∈ ℬ → ∀ ⦃B₂⦄, B₂ ∈ ℬ → ∃ B₃ ∈ ℬ, B₃ ⊆ B₁ ∩ B₂)

theorem isClosedFilterBase_def {T : Type*} [TopologicalSpace T] (ℬ : Set (Set T)) :
    IsClosedFilterBase ℬ =
      (ℬ.Nonempty ∧ ∅ ∉ ℬ ∧ (∀ B ∈ ℬ, IsClosed B) ∧
        (∀ ⦃B₁⦄, B₁ ∈ ℬ → ∀ ⦃B₂⦄, B₂ ∈ ℬ → ∃ B₃ ∈ ℬ, B₃ ⊆ B₁ ∩ B₂)) := by
  rfl

@[simp, grind =]
theorem isClosedFilterBase_iff {T : Type*} [TopologicalSpace T] {ℬ : Set (Set T)} :
    IsClosedFilterBase ℬ ↔
      ℬ.Nonempty ∧ ∅ ∉ ℬ ∧ (∀ B ∈ ℬ, IsClosed B) ∧
        (∀ ⦃B₁⦄, B₁ ∈ ℬ → ∀ ⦃B₂⦄, B₂ ∈ ℬ → ∃ B₃ ∈ ℬ, B₃ ⊆ B₁ ∩ B₂) := by
  rfl

/-- The closed filter of closed supersets generated by a family $\mathcal{B}$ of subsets of $T$. -/
def closedFilterOfBase {T : Type*} [TopologicalSpace T] (ℬ : Set (Set T)) : Set (Set T) :=
  {F : Set T | IsClosed F ∧ ∃ B ∈ ℬ, B ⊆ F}

theorem closedFilterOfBase_def {T : Type*} [TopologicalSpace T] (ℬ : Set (Set T)) :
    closedFilterOfBase ℬ = {F : Set T | IsClosed F ∧ ∃ B ∈ ℬ, B ⊆ F} := by
  rfl

@[simp, grind =]
theorem mem_closedFilterOfBase_iff {T : Type*} [TopologicalSpace T] {ℬ : Set (Set T)}
    {F : Set T} :
    F ∈ closedFilterOfBase ℬ ↔ IsClosed F ∧ ∃ B ∈ ℬ, B ⊆ F := by
  rfl

/-- Every family of closed sets is contained in the closed filter it generates. -/
theorem subset_closedFilterOfBase {T : Type*} [TopologicalSpace T] {ℬ : Set (Set T)}
    (hℬ : ∀ B ∈ ℬ, IsClosed B) : ℬ ⊆ closedFilterOfBase ℬ :=
  fun B hB ↦ mem_closedFilterOfBase_iff.mpr ⟨hℬ B hB, B, hB, Subset.rfl⟩

/-- The intersection of `closedFilterOfBase ℬ` coincides with $\bigcap \mathcal{B}$ whenever every
member of $\mathcal{B}$ is closed. -/
theorem sInter_closedFilterOfBase_eq {T : Type*} [TopologicalSpace T] {ℬ : Set (Set T)}
    (hℬ : ∀ B ∈ ℬ, IsClosed B) : ⋂₀ (closedFilterOfBase ℬ) = ⋂₀ ℬ := by
  refine Subset.antisymm (sInter_subset_sInter (subset_closedFilterOfBase hℬ)) ?_
  intro x hx F hF
  rcases mem_closedFilterOfBase_iff.mp hF with ⟨-, B, hB, hBF⟩
  exact hBF (hx B hB)

/-- The closed supersets of any closed-filter base form a closed filter. -/
theorem IsClosedFilterBase.isClosedFilter_closedFilterOfBase {T : Type*} [TopologicalSpace T]
    {ℬ : Set (Set T)} (hℬ : IsClosedFilterBase ℬ) : IsClosedFilter (closedFilterOfBase ℬ) := by
  rcases isClosedFilterBase_iff.mp hℬ with ⟨⟨B₀, hB₀⟩, hemp, hcl, hdir⟩
  refine isClosedFilter_iff.mpr
    ⟨⟨B₀, mem_closedFilterOfBase_iff.mpr ⟨hcl B₀ hB₀, B₀, hB₀, Subset.rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro h0
    rcases mem_closedFilterOfBase_iff.mp h0 with ⟨-, B, hB, hB0⟩
    exact hemp (eq_empty_of_subset hB0 rfl ▸ hB)
  · intro F hF
    exact (mem_closedFilterOfBase_iff.mp hF).1
  · intro F₁ h₁ F₂ h₂
    rcases mem_closedFilterOfBase_iff.mp h₁ with ⟨hF₁, B₁, hB₁, hsub₁⟩
    rcases mem_closedFilterOfBase_iff.mp h₂ with ⟨hF₂, B₂, hB₂, hsub₂⟩
    obtain ⟨B₃, hB₃, hsub₃⟩ := hdir hB₁ hB₂
    exact mem_closedFilterOfBase_iff.mpr
      ⟨hF₁.inter hF₂, B₃, hB₃, hsub₃.trans (inter_subset_inter hsub₁ hsub₂)⟩
  · intro F hF G hG hFG
    rcases mem_closedFilterOfBase_iff.mp hF with ⟨-, B, hB, hBF⟩
    exact mem_closedFilterOfBase_iff.mpr ⟨hG, B, hB, hBF.trans hFG⟩

/-- A closed-filter base with empty intersection generates a free closed filter. -/
theorem IsClosedFilterBase.isFreeClosedFilter_closedFilterOfBase {T : Type*} [TopologicalSpace T]
    {ℬ : Set (Set T)} (hℬ : IsClosedFilterBase ℬ) (hfree : ⋂₀ ℬ = ∅) :
    IsFreeClosedFilter (closedFilterOfBase ℬ) :=
  isFreeClosedFilter_iff.mpr
    ⟨hℬ.isClosedFilter_closedFilterOfBase,
      (sInter_closedFilterOfBase_eq (isClosedFilterBase_iff.mp hℬ).2.2.1).trans hfree⟩

private lemma biInter_finset_mem_of_isClosedFilter {T : Type*} [TopologicalSpace T]
    {ℱ : Set (Set T)} (hℱ : IsClosedFilter ℱ) (s : Finset ℱ) :
    (⋂ F ∈ s, F.val) ∈ ℱ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hℱ.univ_mem
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact hℱ.inter_mem a.property ih

/-- No compact topological space admits a free closed filter. -/
theorem not_isFreeClosedFilter_of_compactSpace {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (ℱ : Set (Set T)) : ¬ IsFreeClosedFilter ℱ := by
  intro h
  rcases isFreeClosedFilter_iff.mp h with ⟨hℱ, hfree⟩
  have hcov : (univ : Set T) ⊆ ⋃ F : ℱ, F.valᶜ := by
    intro x _
    by_contra hx
    have hmem : x ∈ ⋂₀ ℱ := fun F hF ↦ by_contra fun hxF ↦ hx (mem_iUnion.mpr ⟨⟨F, hF⟩, hxF⟩)
    rw [hfree] at hmem
    exact hmem
  obtain ⟨s, hs⟩ :=
    isCompact_univ.elim_finite_subcover (fun F : ℱ ↦ F.valᶜ) (fun F ↦
        (hℱ.isClosed F.property).isOpen_compl)
      hcov
  have hemp : (⋂ F ∈ s, F.val) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    rcases mem_iUnion₂.mp (hs (mem_univ x)) with ⟨F, hFs, hxFc⟩
    exact hxFc (mem_iInter₂.mp hx F hFs)
  exact hℱ.empty_notMem (hemp ▸ biInter_finset_mem_of_isClosedFilter hℱ s)

end ClosedFilters

section FilterSmallAndOmegaOneSeq

/-- A subset $S \subseteq T$ is *$\mathcal{F}$-small* with respect to a family $\mathcal{F}$ of
subsets of $T$ if some $F \in \mathcal{F}$ is disjoint from $S$. -/
def IsFilterSmall {T : Type*} (ℱ : Set (Set T)) (S : Set T) : Prop :=
  ∃ F ∈ ℱ, S ∩ F = ∅

theorem isFilterSmall_def {T : Type*} (ℱ : Set (Set T)) (S : Set T) :
    IsFilterSmall ℱ S = (∃ F ∈ ℱ, S ∩ F = ∅) := by
  rfl

@[simp, grind =]
theorem isFilterSmall_iff {T : Type*} {ℱ : Set (Set T)} {S : Set T} :
    IsFilterSmall ℱ S ↔ ∃ F ∈ ℱ, S ∩ F = ∅ := by
  rfl

/-- Subsets of an $\mathcal{F}$-small set are $\mathcal{F}$-small. -/
theorem IsFilterSmall.mono {T : Type*} {ℱ : Set (Set T)} {S₁ S₂ : Set T}
    (h : IsFilterSmall ℱ S₂) (hsub : S₁ ⊆ S₂) : IsFilterSmall ℱ S₁ := by
  obtain ⟨F, hF, hSF⟩ := isFilterSmall_iff.mp h
  exact isFilterSmall_iff.mpr ⟨F, hF, eq_empty_of_subset (inter_subset_inter_left F hsub) hSF⟩

/-- For a family $\mathcal{B}$ of closed subsets, $\mathcal{F}$-smallness for
`closedFilterOfBase ℬ` is equivalent to $\mathcal{B}$-smallness. -/
theorem isFilterSmall_closedFilterOfBase_iff {T : Type*} [TopologicalSpace T] {ℬ : Set (Set T)}
    (hℬ : ∀ B ∈ ℬ, IsClosed B) {S : Set T} :
    IsFilterSmall (closedFilterOfBase ℬ) S ↔ IsFilterSmall ℬ S := by
  simp only [isFilterSmall_iff, mem_closedFilterOfBase_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨F, ⟨-, B, hB, hBF⟩, hSF⟩
    exact ⟨B, hB, eq_empty_of_subset (inter_subset_inter_right S hBF) hSF⟩
  · rintro ⟨B, hB, hSB⟩
    exact ⟨B, ⟨hℬ B hB, B, hB, Subset.rfl⟩, hSB⟩

/-- Vertical slice $\{y \in T \mid (x, y) \in R\}$ of a binary relation $R \subseteq T \times T$ at
$x \in T$. -/
def relSlice {T : Type*} (R : Set (T × T)) (x : T) : Set T :=
  {y : T | (x, y) ∈ R}

theorem relSlice_def {T : Type*} (R : Set (T × T)) (x : T) :
    relSlice R x = {y : T | (x, y) ∈ R} := by
  rfl

@[simp, grind =]
theorem mem_relSlice_iff {T : Type*} {R : Set (T × T)} {x y : T} :
    y ∈ relSlice R x ↔ (x, y) ∈ R := by
  rfl

/-- A relation $R \subseteq T \times T$ is *$\mathcal{F}$-small-valued* if every vertical slice
`relSlice R x` is $\mathcal{F}$-small. -/
def IsFilterSmallValued {T : Type*} (ℱ : Set (Set T)) (R : Set (T × T)) : Prop :=
  ∀ x : T, IsFilterSmall ℱ (relSlice R x)

theorem isFilterSmallValued_def {T : Type*} (ℱ : Set (Set T)) (R : Set (T × T)) :
    IsFilterSmallValued ℱ R = ∀ x : T, IsFilterSmall ℱ (relSlice R x) := by
  rfl

@[simp, grind =]
theorem isFilterSmallValued_iff {T : Type*} {ℱ : Set (Set T)} {R : Set (T × T)} :
    IsFilterSmallValued ℱ R ↔ ∀ x : T, IsFilterSmall ℱ (relSlice R x) := by
  rfl

/-- An injective $\omega_1$-indexed family $x : [0, \omega_1) \to T$ is *increasing with respect to
$(L, R)$* if for every $\beta < \omega_1$,
$L[x_\beta] \cap \mathrm{range}(x) \subseteq \{x_\alpha \mid \alpha \le \beta\} \subseteq
R[x_\beta] \cap \mathrm{range}(x)$. -/
def IsIncreasingOmegaOneSeq {T : Type u} (L R : Set (T × T))
    (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T) : Prop :=
  Function.Injective x ∧
    ∀ β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}),
      relSlice L (x β) ∩ Set.range x ⊆ x '' Set.Iic β ∧
        x '' Set.Iic β ⊆ relSlice R (x β) ∩ Set.range x

theorem isIncreasingOmegaOneSeq_def {T : Type u} (L R : Set (T × T))
    (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T) :
    IsIncreasingOmegaOneSeq L R x =
      (Function.Injective x ∧
        ∀ β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}),
          relSlice L (x β) ∩ Set.range x ⊆ x '' Set.Iic β ∧
            x '' Set.Iic β ⊆ relSlice R (x β) ∩ Set.range x) := by
  rfl

@[simp, grind =]
theorem isIncreasingOmegaOneSeq_iff {T : Type u} {L R : Set (T × T)}
    {x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T} :
    IsIncreasingOmegaOneSeq L R x ↔
      Function.Injective x ∧
        ∀ β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}),
          relSlice L (x β) ∩ Set.range x ⊆ x '' Set.Iic β ∧
            x '' Set.Iic β ⊆ relSlice R (x β) ∩ Set.range x := by
  rfl

/-- An increasing $\omega_1$-sequence is injective. -/
theorem IsIncreasingOmegaOneSeq.injective {T : Type u} {L R : Set (T × T)}
    {x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T} (h : IsIncreasingOmegaOneSeq L R x) :
    Function.Injective x :=
  (isIncreasingOmegaOneSeq_iff.mp h).1

/-- Along an increasing $\omega_1$-sequence for $(L, R)$, if $\beta < \alpha$, then
$x_\alpha \notin L[x_\beta]$. -/
theorem IsIncreasingOmegaOneSeq.not_mem_relSlice_left_of_gt {T : Type u} {L R : Set (T × T)}
    {x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T} (h : IsIncreasingOmegaOneSeq L R x)
    {α β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})} (hβα : β < α) :
    x α ∉ relSlice L (x β) := by
  intro hxL
  rcases ((isIncreasingOmegaOneSeq_iff.mp h).2 β).1 ⟨hxL, α, rfl⟩ with ⟨γ, hγβ, hγeq⟩
  exact not_le_of_gt hβα (h.injective hγeq ▸ hγβ)

/-- Along an increasing $\omega_1$-sequence for $(L, R)$, if $\alpha \le \beta$, then
$x_\alpha \in R[x_\beta]$. -/
theorem IsIncreasingOmegaOneSeq.mem_relSlice_right_of_le {T : Type u} {L R : Set (T × T)}
    {x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T} (h : IsIncreasingOmegaOneSeq L R x)
    {α β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})} (hαβ : α ≤ β) :
    x α ∈ relSlice R (x β) :=
  (((isIncreasingOmegaOneSeq_iff.mp h).2 β).2 ⟨α, hαβ, rfl⟩).1

/-- Enlarging the upper relation $R$ preserves `IsIncreasingOmegaOneSeq`. -/
theorem IsIncreasingOmegaOneSeq.mono_right {T : Type u} {L R₁ R₂ : Set (T × T)}
    {x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T} (h : IsIncreasingOmegaOneSeq L R₁ x)
    (hR : R₁ ⊆ R₂) : IsIncreasingOmegaOneSeq L R₂ x := by
  rcases isIncreasingOmegaOneSeq_iff.mp h with ⟨hinj, hβ⟩
  refine isIncreasingOmegaOneSeq_iff.mpr ⟨hinj, fun β ↦ ⟨(hβ β).1, (hβ β).2.trans ?_⟩⟩
  exact inter_subset_inter_left _ fun _ hy ↦ mem_relSlice_iff.mpr (hR (mem_relSlice_iff.mp hy))

end FilterSmallAndOmegaOneSeq

section OmegaOneAndCountableTightness

/-- If $\beta < \omega_1$, then $\beta + 1 < \omega_1$. -/
theorem succ_lt_omega_one (β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    Order.succ β.val < Ordinal.omega 1 := by
  rcases β with ⟨b, hb⟩
  change Order.succ b < Ordinal.omega 1
  rw [← Cardinal.ord_aleph] at hb ⊢
  exact (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt hb

/-- Every proper initial segment $[0, \beta)$ of $[0, \omega_1)$ is countable. -/
theorem countable_Iio_omega_one (β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    (Set.Iio β).Countable := by
  rcases β with ⟨b, hb⟩
  have hlt : b.card < Cardinal.aleph 1 := by
    rw [← Cardinal.ord_aleph] at hb
    exact Cardinal.lt_ord.mp hb
  have hcard : b.card ≤ Cardinal.aleph0 := by
    rwa [← Cardinal.succ_aleph0, Order.lt_succ_iff] at hlt
  let f : ↥(Set.Iio (⟨b, hb⟩ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) → Set.Iio b :=
    fun α ↦ ⟨α.val.val, α.property⟩
  have hinj : Function.Injective f := fun x y h ↦ by
    have h1 : x.val.val = y.val.val := congrArg (fun z : Set.Iio b ↦ z.val) h
    exact Subtype.ext (Subtype.ext h1)
  refine countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp ?_)
  calc Cardinal.mk ↥(Set.Iio (⟨b, hb⟩ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})))
      ≤ Cardinal.mk ↥(Set.Iio b) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.lift.{u + 1, u} b.card := Ordinal.cardinalMk_Iio b
    _ ≤ Cardinal.lift.{u + 1, u} Cardinal.aleph0 := Cardinal.lift_le.mpr hcard
    _ = Cardinal.aleph0 := Cardinal.lift_aleph0

/-- Every closed initial segment $[0, \beta]$ of $[0, \omega_1)$ is countable. -/
theorem countable_Iic_omega_one (β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    (Set.Iic β).Countable :=
  (countable_Iio_omega_one ⟨Order.succ β.val, succ_lt_omega_one β⟩).mono fun α hα ↦
    show α.val < Order.succ β.val from Order.lt_succ_of_le hα

/-- Every countable subset of $[0, \omega_1)$ has a strict upper bound in $[0, \omega_1)$. -/
theorem exists_lt_omega_one_of_countable {C : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    (hC : C.Countable) : ∃ β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), ∀ α ∈ C, α < β := by
  obtain ⟨β, hβ, hlt⟩ :=
    hC.exists_lt_omega_one_forall_lt (r := Subtype.val) fun α _ ↦ α.property
  exact ⟨⟨β, hβ⟩, hlt⟩

/-- Every countable subset of $[0, \omega_1)$ is bounded above in $[0, \omega_1)$. -/
theorem exists_upperBound_omega_one_of_countable
    {C : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))} (hC : C.Countable) :
    ∃ β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), ∀ α ∈ C, α ≤ β := by
  obtain ⟨β, hβ⟩ := exists_lt_omega_one_of_countable hC
  exact ⟨β, fun α hα ↦ (hβ α hα).le⟩

/-- A topological space $X$ has countable tightness if and only if every subset closed under
closures of countable subsets is closed in $X$. -/
theorem isCountablyTight_iff_forall_isClosed_of_countable_closure_subset
    (X : Type*) [TopologicalSpace X] :
    IsCountablyTight X ↔
      ∀ S : Set X, (∀ A : Set X, A ⊆ S → A.Countable → closure A ⊆ S) → IsClosed S := by
  refine ⟨fun hX S hS ↦ isClosed_of_closure_subset fun x hx ↦ ?_, fun h A x hx ↦ ?_⟩
  · obtain ⟨B, hBS, hBcnt, hxB⟩ := hX hx
    exact hS B hBS hBcnt hxB
  · classical
    let S : Set X := {y : X | ∃ B : Set X, B ⊆ A ∧ B.Countable ∧ y ∈ closure B}
    have hAS : A ⊆ S := fun a ha ↦
      ⟨{a}, singleton_subset_iff.mpr ha, countable_singleton a, subset_closure (mem_singleton a)⟩
    have hScl : IsClosed S := h S fun C hCS hCcnt z hz ↦ by
      choose f hfA hfcnt hcf using fun c : C ↦ hCS c.property
      have : Countable C := hCcnt.to_subtype
      refine ⟨⋃ c : C, f c, iUnion_subset hfA, countable_iUnion hfcnt, ?_⟩
      refine closure_minimal (fun c hc ↦ ?_) isClosed_closure hz
      exact closure_mono (subset_iUnion f ⟨c, hc⟩) (hcf ⟨c, hc⟩)
    exact closure_minimal hAS hScl hx

/-- In a compact space $K$, any subset $S \subseteq K$ containing the closure of each of its
countable subsets is countably compact. -/
theorem isCountablyCompact_of_countable_closure_subset {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {S : Set K}
    (hS : ∀ A : Set K, A ⊆ S → A.Countable → closure A ⊆ S) : IsCountablyCompact S := by
  classical
  rw [isCountablyCompact_iff_countable_open_cover]
  intro U hUo hcov
  by_contra hno
  have hno' : ∀ t : Finset ℕ, ∃ x : K, x ∈ S ∧ x ∉ ⋃ i ∈ t, U i :=
    fun t ↦ not_subset.mp fun ht ↦ hno ⟨t, ht⟩
  choose x hxS hxn using hno'
  have hsub : range x ⊆ S := range_subset_iff.mpr hxS
  have hcl : closure (range x) ⊆ S := hS (range x) hsub (countable_range x)
  obtain ⟨t, ht⟩ :=
    isClosed_closure.isCompact.elim_finite_subcover U hUo (hcl.trans hcov)
  exact hxn t (ht (subset_closure (mem_range_self t)))

/-- Subtype formulation of `isCountablyCompact_of_countable_closure_subset`. -/
theorem countablyCompactSpace_subtype_of_countable_closure_subset {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {S : Set K}
    (hS : ∀ A : Set K, A ⊆ S → A.Countable → closure A ⊆ S) : CountablyCompactSpace ↥S :=
  isCountablyCompact_iff_countablyCompactSpace.mp
    (isCountablyCompact_of_countable_closure_subset hS)

/-- Every countable topological space has countable tightness. -/
theorem isCountablyTight_of_countable (X : Type*) [TopologicalSpace X] [Countable X] :
    IsCountablyTight X :=
  fun A _ hx ↦ ⟨A, Subset.rfl, to_countable A, hx⟩

/-- Every sequential topological space has countable tightness. -/
theorem isCountablyTight_of_sequentialSpace (X : Type*) [TopologicalSpace X]
    [SequentialSpace X] : IsCountablyTight X := by
  classical
  intro A x hx
  let S : Set X := {y : X | ∃ B : Set X, B ⊆ A ∧ B.Countable ∧ y ∈ closure B}
  have hAS : A ⊆ S := fun a ha ↦
    ⟨{a}, singleton_subset_iff.mpr ha, countable_singleton a, subset_closure (mem_singleton a)⟩
  have hS_seq : IsSeqClosed S := fun u z hu huz ↦ by
    choose B hBA hBcnt huB using hu
    exact ⟨⋃ n, B n, iUnion_subset hBA, countable_iUnion hBcnt,
      isClosed_closure.mem_of_tendsto huz
        (Eventually.of_forall fun n ↦ closure_mono (subset_iUnion B n) (huB n))⟩
  exact closure_minimal hAS hS_seq.isClosed hx

/-- Explicit-topology formulation of `TopologicalSpace.isCountablyTight_of_sequentialSpace`. -/
lemma isCountablyTightFor_of_sequentialSpace (X : Type*) (τ : TopologicalSpace X)
    [@SequentialSpace X τ] : IsCountablyTightFor τ :=
  @isCountablyTight_of_sequentialSpace X τ _

end OmegaOneAndCountableTightness

section BaseCaseAndSharpness

/-- Small-carrier copy of the initial segment $[0, \omega_1)$ in `Type u`, equipped with its
canonical well-order and order topology. -/
@[ext]
structure OrdinalOmegaOne : Type u where
  /-- Underlying point in `(Ordinal.omega 1 : Ordinal.{u}).ToType`. -/
  toType : (Ordinal.omega 1 : Ordinal.{u}).ToType

/-- Linear order on `OrdinalOmegaOne` induced from `(Ordinal.omega 1 : Ordinal.{u}).ToType`. -/
noncomputable instance instLinearOrderOrdinalOmegaOne : LinearOrder OrdinalOmegaOne.{u} :=
  LinearOrder.lift' OrdinalOmegaOne.toType fun _ _ ↦ OrdinalOmegaOne.ext

/-- Order topology on `OrdinalOmegaOne`. -/
noncomputable instance instTopologicalSpaceOrdinalOmegaOne : TopologicalSpace OrdinalOmegaOne.{u} :=
  Preorder.topology OrdinalOmegaOne.{u}

/-- `OrdinalOmegaOne` carries the order topology. -/
instance instOrderTopologyOrdinalOmegaOne : OrderTopology OrdinalOmegaOne.{u} :=
  ⟨rfl⟩

/-- Order isomorphism between `Set.Iio (Ordinal.omega 1 : Ordinal.{u})` and
`OrdinalOmegaOne.{u}`. -/
noncomputable def OrdinalOmegaOne.orderIsoIio :
    Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃o OrdinalOmegaOne.{u} :=
  Ordinal.ToType.mk.trans
    { toFun := OrdinalOmegaOne.mk
      invFun := OrdinalOmegaOne.toType
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

/-- Underlying ordinal value in `Ordinal.{u}` of a point of `OrdinalOmegaOne.{u}`. -/
noncomputable def OrdinalOmegaOne.val (x : OrdinalOmegaOne.{u}) : Ordinal.{u} :=
  (OrdinalOmegaOne.orderIsoIio.symm x).val

/-- Every point of `OrdinalOmegaOne.{u}` has ordinal value strictly below $\omega_1$. -/
theorem OrdinalOmegaOne.prop (x : OrdinalOmegaOne.{u}) : x.val < Ordinal.omega 1 :=
  (OrdinalOmegaOne.orderIsoIio.symm x).property

private lemma val_orderIsoIio (α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    (OrdinalOmegaOne.orderIsoIio α).val = α.val := by
  simp [OrdinalOmegaOne.val]

private lemma val_lt_val_iff {x y : OrdinalOmegaOne.{u}} : x.val < y.val ↔ x < y :=
  OrdinalOmegaOne.orderIsoIio.symm.lt_iff_lt

private lemma val_le_val_iff {x y : OrdinalOmegaOne.{u}} : x.val ≤ y.val ↔ x ≤ y :=
  OrdinalOmegaOne.orderIsoIio.symm.le_iff_le

/-- Successor operation $\beta \mapsto \beta + 1$ on `OrdinalOmegaOne.{u}`. -/
noncomputable def OrdinalOmegaOne.succ (x : OrdinalOmegaOne.{u}) : OrdinalOmegaOne.{u} :=
  OrdinalOmegaOne.orderIsoIio
    ⟨Order.succ x.val, succ_lt_omega_one (OrdinalOmegaOne.orderIsoIio.symm x)⟩

private lemma lt_succ_ordinalOmegaOne (x : OrdinalOmegaOne.{u}) : x < x.succ := by
  rw [← val_lt_val_iff, OrdinalOmegaOne.succ, val_orderIsoIio]
  exact Order.lt_succ x.val

private lemma lt_succ_iff_le_ordinalOmegaOne {x y : OrdinalOmegaOne.{u}} :
    y < x.succ ↔ y ≤ x := by
  rw [← val_lt_val_iff, ← val_le_val_iff, OrdinalOmegaOne.succ, val_orderIsoIio]
  exact Order.lt_succ_iff

private lemma zero_lt_omega_one_ord : (0 : Ordinal.{u}) < Ordinal.omega 1 :=
  Ordinal.omega_pos 1

private lemma one_lt_omega_one_ord : (1 : Ordinal.{u}) < Ordinal.omega 1 := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, Ordinal.card_one]
  exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans (by simp)

/-- `OrdinalOmegaOne` is nontrivial. -/
instance instNontrivialOrdinalOmegaOne : Nontrivial OrdinalOmegaOne.{u} :=
  ⟨OrdinalOmegaOne.orderIsoIio ⟨0, zero_lt_omega_one_ord⟩,
    OrdinalOmegaOne.orderIsoIio ⟨1, one_lt_omega_one_ord⟩, fun h ↦
      zero_ne_one (congrArg Subtype.val (OrdinalOmegaOne.orderIsoIio.injective h))⟩

/-- `OrdinalOmegaOne` is Hausdorff ($T_2$). -/
instance instT2SpaceOrdinalOmegaOne : T2Space OrdinalOmegaOne.{u} :=
  inferInstance

private lemma wellFounded_lt_ordinalOmegaOne :
    WellFounded ((· < ·) : OrdinalOmegaOne.{u} → OrdinalOmegaOne.{u} → Prop) :=
  RelEmbedding.wellFounded
    ⟨⟨OrdinalOmegaOne.val, fun _ _ h ↦ le_antisymm (val_le_val_iff.mp h.le)
      (val_le_val_iff.mp h.ge)⟩, val_lt_val_iff⟩ wellFounded_lt

/-- `OrdinalOmegaOne` is countably compact: the tail suprema of any sequence in $[0, \omega_1)$
stabilize at a cluster point in $[0, \omega_1)$. -/
instance instCountablyCompactSpaceOrdinalOmegaOne : CountablyCompactSpace OrdinalOmegaOne.{u} := by
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_seq_clusterPt]
  intro x _
  let c : ℕ → Ordinal.{u} := fun k ↦ ⨆ m : {m : ℕ // k ≤ m}, (x m.val).val
  have hc_lt : ∀ k : ℕ, c k < Ordinal.omega 1 :=
    fun k ↦ Ordinal.iSup_lt_omega_one fun m ↦ (x m.val).prop
  let b : ℕ → OrdinalOmegaOne.{u} := fun k ↦ OrdinalOmegaOne.orderIsoIio ⟨c k, hc_lt k⟩
  have hb_lub : ∀ k : ℕ, IsLUB (x '' Ici k) (b k) := by
    intro k
    refine ⟨?_, ?_⟩
    · rintro _ ⟨m, hkm, rfl⟩
      rw [← val_le_val_iff, val_orderIsoIio]
      exact le_ciSup (f := fun j : {m : ℕ // k ≤ m} ↦ (x j.val).val)
        Ordinal.bddAbove_of_small ⟨m, hkm⟩
    · intro u hu
      rw [← val_le_val_iff, val_orderIsoIio]
      have : Nonempty {m : ℕ // k ≤ m} := ⟨⟨k, le_rfl⟩⟩
      exact ciSup_le fun m : {m : ℕ // k ≤ m} ↦ val_le_val_iff.mpr (hu ⟨m.val, m.property, rfl⟩)
  have hb_mem : ∀ k : ℕ, b k ∈ closure (x '' Ici k) :=
    fun k ↦ (hb_lub k).mem_closure ⟨x k, k, self_mem_Ici, rfl⟩
  have hb_anti : Antitone b := fun k₁ k₂ hk ↦
    (hb_lub k₂).2 (by
      rintro _ ⟨m, hmk₂, rfl⟩
      exact (hb_lub k₁).1 ⟨m, mem_Ici.mpr (hk.trans (mem_Ici.mp hmk₂)), rfl⟩)
  have hne : (range b).Nonempty := range_nonempty b
  let a : OrdinalOmegaOne.{u} := WellFounded.min wellFounded_lt_ordinalOmegaOne (range b) hne
  have ha_mem : a ∈ range b := WellFounded.min_mem wellFounded_lt_ordinalOmegaOne (range b) hne
  rcases ha_mem with ⟨N, hN⟩
  refine ⟨a, mem_univ a, mapClusterPt_atTop_iff_forall_mem_closure.mpr fun k ↦ ?_⟩
  rcases le_total k N with hkN | hNk
  · exact closure_mono (image_mono (Ici_subset_Ici.mpr hkN)) (hN ▸ hb_mem N)
  · have hle : b k ≤ a := hN ▸ hb_anti hNk
    have hnotlt : ¬ b k < a := fun hlt ↦
      WellFounded.not_lt_min wellFounded_lt_ordinalOmegaOne (range b) (mem_range_self k) hlt
    have heq : b k = a := le_antisymm hle (le_of_not_gt hnotlt)
    exact heq ▸ hb_mem k

/-- `OrdinalOmegaOne` is not compact: the open cover $\{[0, \beta) \mid \beta < \omega_1\}$ has no
finite subcover. -/
theorem not_compactSpace_ordinalOmegaOne : ¬ CompactSpace OrdinalOmegaOne.{u} := by
  intro hcomp
  have hcov : (univ : Set OrdinalOmegaOne.{u}) ⊆ ⋃ β : OrdinalOmegaOne.{u}, Set.Iio β :=
    fun x _ ↦ mem_iUnion.mpr ⟨x.succ, lt_succ_ordinalOmegaOne x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Set.Iio (fun _ ↦ isOpen_Iio) hcov
  have hcnt : (OrdinalOmegaOne.orderIsoIio.symm '' (s : Set OrdinalOmegaOne.{u})).Countable :=
    s.countable_toSet.image _
  obtain ⟨γ, hγ⟩ := exists_upperBound_omega_one_of_countable hcnt
  rcases mem_iUnion₂.mp (hs (mem_univ (OrdinalOmegaOne.orderIsoIio γ))) with ⟨β, hβs, hlt⟩
  have hle : β ≤ OrdinalOmegaOne.orderIsoIio γ := by
    simpa using OrdinalOmegaOne.orderIsoIio.monotone (hγ _ (mem_image_of_mem _ hβs))
  exact not_lt_of_ge hle hlt

/-- Closed tail-interval filter base $\{[\beta, \omega_1) \mid \beta \in \mathrm{OrdinalOmegaOne}\}$
on `OrdinalOmegaOne`. -/
noncomputable def ordinalOmegaOneTailBase : Set (Set OrdinalOmegaOne.{u}) :=
  Set.range Set.Ici

theorem ordinalOmegaOneTailBase_def :
    ordinalOmegaOneTailBase.{u} = Set.range Set.Ici := by
  rfl

@[simp, grind =]
theorem mem_ordinalOmegaOneTailBase_iff {B : Set OrdinalOmegaOne.{u}} :
    B ∈ ordinalOmegaOneTailBase.{u} ↔ ∃ β : OrdinalOmegaOne.{u}, Set.Ici β = B := by
  rfl

/-- Closed tail filter generated by `ordinalOmegaOneTailBase` on `OrdinalOmegaOne`. -/
noncomputable def ordinalOmegaOneTailFilter : Set (Set OrdinalOmegaOne.{u}) :=
  closedFilterOfBase ordinalOmegaOneTailBase.{u}

theorem ordinalOmegaOneTailFilter_def :
    ordinalOmegaOneTailFilter.{u} = closedFilterOfBase ordinalOmegaOneTailBase.{u} := by
  rfl

/-- The closed tail intervals on `OrdinalOmegaOne` form a closed-filter base. -/
theorem isClosedFilterBase_ordinalOmegaOneTailBase :
    IsClosedFilterBase ordinalOmegaOneTailBase.{u} := by
  refine isClosedFilterBase_iff.mpr
    ⟨⟨Set.Ici (OrdinalOmegaOne.orderIsoIio ⟨0, zero_lt_omega_one_ord⟩), _, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨β, hβ⟩
    exact (eq_empty_iff_forall_notMem.mp hβ) β self_mem_Ici
  · rintro _ ⟨β, rfl⟩
    exact isClosed_Ici
  · rintro _ ⟨β₁, rfl⟩ _ ⟨β₂, rfl⟩
    exact ⟨Set.Ici (max β₁ β₂), ⟨max β₁ β₂, rfl⟩,
      fun x hx ↦ ⟨(le_max_left β₁ β₂).trans hx, (le_max_right β₁ β₂).trans hx⟩⟩

/-- The closed tail filter on `OrdinalOmegaOne` is a free closed filter. -/
theorem isFreeClosedFilter_ordinalOmegaOneTailFilter :
    IsFreeClosedFilter ordinalOmegaOneTailFilter.{u} := by
  refine isClosedFilterBase_ordinalOmegaOneTailBase.isFreeClosedFilter_closedFilterOfBase ?_
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  exact not_le_of_gt (lt_succ_ordinalOmegaOne x) (hx (Set.Ici x.succ) ⟨x.succ, rfl⟩)

/-- On `OrdinalOmegaOne`, the closed relation $\{(x, y) \mid y \le x\}$ is closed and
$\mathcal{F}$-small-valued with respect to `ordinalOmegaOneTailFilter`. -/
theorem isFilterSmallValued_le_ordinalOmegaOne :
    IsClosed {p : OrdinalOmegaOne.{u} × OrdinalOmegaOne.{u} | p.2 ≤ p.1} ∧
      IsFilterSmallValued ordinalOmegaOneTailFilter.{u}
        {p : OrdinalOmegaOne.{u} × OrdinalOmegaOne.{u} | p.2 ≤ p.1} := by
  refine ⟨isClosed_le continuous_snd continuous_fst, isFilterSmallValued_iff.mpr fun x ↦ ?_⟩
  refine isFilterSmall_iff.mpr ⟨Set.Ici x.succ,
    subset_closedFilterOfBase
      (isClosedFilterBase_iff.mp isClosedFilterBase_ordinalOmegaOneTailBase).2.2.1 ⟨x.succ, rfl⟩,
    ?_⟩
  refine eq_empty_iff_forall_notMem.mpr fun y ⟨hyx, hxy⟩ ↦ ?_
  exact not_lt_of_ge (hxy.trans (mem_relSlice_iff.mp hyx)) (lt_succ_ordinalOmegaOne x)

/-- Base case (under standard Lean axioms): the canonical bijection
`OrdinalOmegaOne.orderIsoIio : Set.Iio (Ordinal.omega 1) → OrdinalOmegaOne` is an increasing
$\omega_1$-sequence for $\{(x, y) \mid y \le x\}$ and $\{(x, y) \mid y < x + 1\}$. -/
theorem isIncreasingOmegaOneSeq_ordinalOmegaOne :
    IsIncreasingOmegaOneSeq
      {p : OrdinalOmegaOne.{u} × OrdinalOmegaOne.{u} | p.2 ≤ p.1}
      {p : OrdinalOmegaOne.{u} × OrdinalOmegaOne.{u} | p.2 < p.1.succ}
      OrdinalOmegaOne.orderIsoIio := by
  refine isIncreasingOmegaOneSeq_iff.mpr ⟨OrdinalOmegaOne.orderIsoIio.injective, fun β ↦ ⟨?_, ?_⟩⟩
  · rintro y ⟨hy, α, rfl⟩
    exact ⟨α, OrdinalOmegaOne.orderIsoIio.le_iff_le.mp (mem_relSlice_iff.mp hy), rfl⟩
  · rintro _ ⟨α, hαβ, rfl⟩
    exact ⟨mem_relSlice_iff.mpr
      (lt_succ_iff_le_ordinalOmegaOne.mpr (OrdinalOmegaOne.orderIsoIio.monotone hαβ)), α, rfl⟩

/-- No countable type admits an increasing $\omega_1$-sequence for any relations $(L, R)$. -/
theorem not_exists_isIncreasingOmegaOneSeq_of_countable {T : Type u} [Countable T]
    (L R : Set (T × T)) :
    ¬ ∃ x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T, IsIncreasingOmegaOneSeq L R x := by
  rintro ⟨x, hx⟩
  have hcnt : Countable (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := hx.injective.countable
  obtain ⟨β, hβ⟩ := exists_lt_omega_one_of_countable (@countable_univ _ hcnt)
  exact lt_irrefl β (hβ β (mem_univ β))

/-- Cofinite closed filter on the discrete countable space `ULift.{u} ℕ`. -/
def uliftNatCofiniteFilter : Set (Set (ULift.{u} ℕ)) :=
  {F : Set (ULift.{u} ℕ) | Fᶜ.Finite}

theorem uliftNatCofiniteFilter_def :
    uliftNatCofiniteFilter.{u} = {F : Set (ULift.{u} ℕ) | Fᶜ.Finite} := by
  rfl

@[simp, grind =]
theorem mem_uliftNatCofiniteFilter_iff {F : Set (ULift.{u} ℕ)} :
    F ∈ uliftNatCofiniteFilter.{u} ↔ Fᶜ.Finite := by
  rfl

/-- `uliftNatCofiniteFilter` is a free closed filter on `ULift.{u} ℕ`. -/
theorem isFreeClosedFilter_uliftNatCofiniteFilter :
    IsFreeClosedFilter uliftNatCofiniteFilter.{u} := by
  refine isFreeClosedFilter_iff.mpr ⟨isClosedFilter_iff.mpr
    ⟨⟨univ, by simp [uliftNatCofiniteFilter]⟩, ?_, fun _ _ ↦ isClosed_discrete _, ?_, ?_⟩, ?_⟩
  · intro hemp
    have hinf : (univ : Set (ULift.{u} ℕ)).Infinite := infinite_univ
    exact hinf (by simpa [uliftNatCofiniteFilter] using hemp)
  · intro F₁ h₁ F₂ h₂
    change (F₁ ∩ F₂)ᶜ.Finite
    rw [compl_inter]
    exact h₁.union h₂
  · intro F hF G _ hFG
    exact hF.subset (compl_subset_compl.mpr hFG)
  · refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hmem : ({x}ᶜ : Set (ULift.{u} ℕ)) ∈ uliftNatCofiniteFilter.{u} := by
      simp [uliftNatCofiniteFilter]
    exact hx {x}ᶜ hmem rfl

/-- On `ULift.{u} ℕ`, the diagonal `SetRel.id` is closed and
`uliftNatCofiniteFilter`-small-valued. -/
theorem isFilterSmallValued_idRel_uliftNatCofiniteFilter :
    IsClosed (SetRel.id : Set (ULift.{u} ℕ × ULift.{u} ℕ)) ∧
      IsFilterSmallValued uliftNatCofiniteFilter.{u} SetRel.id := by
  refine ⟨isClosed_discrete _, isFilterSmallValued_iff.mpr fun x ↦ isFilterSmall_iff.mpr
    ⟨{x}ᶜ, by simp [uliftNatCofiniteFilter], ?_⟩⟩
  refine eq_empty_iff_forall_notMem.mpr fun y ⟨hyx, hyc⟩ ↦ hyc ?_
  exact (SetRel.mem_id.mp (mem_relSlice_iff.mp hyx)).symm

/-- `ULift.{u} ℕ` is not countably compact. -/
theorem not_countablyCompactSpace_ulift_nat : ¬ CountablyCompactSpace (ULift.{u} ℕ) := by
  intro hcc
  have hcov : (univ : Set (ULift.{u} ℕ)) ⊆ ⋃ n : ℕ, ({ULift.up n} : Set (ULift.{u} ℕ)) :=
    fun x _ ↦ mem_iUnion.mpr ⟨x.down, rfl⟩
  obtain ⟨t, ht⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.elim_finite_subcover
      (fun _ ↦ isOpen_discrete _) hcov
  have hfin : (univ : Set ℕ).Finite :=
    t.finite_toSet.subset fun n _ ↦ by
      rcases mem_iUnion₂.mp (ht (mem_univ (ULift.up n))) with ⟨m, hmt, heq⟩
      exact (ULift.up.inj (mem_singleton_iff.mp heq)) ▸ hmt
  exact infinite_univ hfin

/-- Sharpness on `ULift.{u} ℕ`: `T2Space`, `¬ CompactSpace`, free closed filter, closed
$\mathcal{F}$-small-valued `SetRel.id`, and open `Set.univ` all hold, yet `CountablyCompactSpace`
fails and no increasing $\omega_1$-sequence exists. -/
theorem not_exists_isIncreasingOmegaOneSeq_ulift_nat :
    ¬ ∃ x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → ULift.{u} ℕ,
      IsIncreasingOmegaOneSeq SetRel.id Set.univ x :=
  not_exists_isIncreasingOmegaOneSeq_of_countable SetRel.id Set.univ

/-- Sharpness of $\mathcal{F}$-smallness: when $L = T \times T$, no increasing $\omega_1$-sequence
exists on any space $T$ (including `OrdinalOmegaOne`). -/
theorem not_exists_isIncreasingOmegaOneSeq_univ {T : Type u} (R : Set (T × T)) :
    ¬ ∃ x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → T,
      IsIncreasingOmegaOneSeq Set.univ R x := by
  rintro ⟨x, hx⟩
  have hlt : (⟨0, zero_lt_omega_one_ord⟩ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) <
      ⟨1, one_lt_omega_one_ord⟩ := Subtype.mk_lt_mk.mpr zero_lt_one
  exact hx.not_mem_relSlice_left_of_gt hlt (mem_relSlice_iff.mpr trivial)

/-- Topology on `Option ℕ` generated by an ultrafilter $\mathcal{F}$ on $\mathbb{N}$, in which
points `some n` are isolated and neighborhoods of `none` restrict to members of $\mathcal{F}$. -/
@[instance_reducible]
def ultrafilterOptionTopology (ℱ : Ultrafilter ℕ) : TopologicalSpace (Option ℕ) where
  IsOpen U := none ∈ U → {n : ℕ | some n ∈ U} ∈ ℱ
  isOpen_univ _ := Filter.univ_mem
  isOpen_inter U₁ U₂ h₁ h₂ h0 := Filter.inter_mem (h₁ h0.1) (h₂ h0.2)
  isOpen_sUnion S hS h0 := by
    rcases mem_sUnion.mp h0 with ⟨U, hUS, h0U⟩
    exact Filter.mem_of_superset (hS U hUS h0U) fun n hn ↦ mem_sUnion.mpr ⟨U, hUS, hn⟩

/-- Open-set characterization for `ultrafilterOptionTopology`. -/
theorem isOpen_ultrafilterOptionTopology_iff {ℱ : Ultrafilter ℕ} {U : Set (Option ℕ)} :
    @IsOpen (Option ℕ) (ultrafilterOptionTopology ℱ) U ↔
      (none ∈ U → {n : ℕ | some n ∈ U} ∈ ℱ) := by
  rfl

/-- Existence of a nonprincipal ultrafilter on $\mathbb{N}$ extending `Filter.cofinite`. -/
theorem exists_ultrafilter_le_cofinite :
    ∃ ℱ : Ultrafilter ℕ, (ℱ : Filter ℕ) ≤ Filter.cofinite :=
  ⟨Ultrafilter.of Filter.cofinite, Ultrafilter.of_le Filter.cofinite⟩

/-- For any nonprincipal ultrafilter $\mathcal{F}$ on $\mathbb{N}$
(`(ℱ : Filter ℕ) ≤ Filter.cofinite`), `ultrafilterOptionTopology ℱ` is Hausdorff ($T_2$). -/
theorem t2Space_ultrafilterOptionTopology {ℱ : Ultrafilter ℕ}
    (hℱ : (ℱ : Filter ℕ) ≤ Filter.cofinite) :
    @T2Space (Option ℕ) (ultrafilterOptionTopology ℱ) := by
  let : TopologicalSpace (Option ℕ) := ultrafilterOptionTopology ℱ
  refine ⟨fun x y hne ↦ ?_⟩
  cases x with
  | none =>
    cases y with
    | none => exact (hne rfl).elim
    | some n =>
      refine ⟨{some n}ᶜ, {some n}, isOpen_ultrafilterOptionTopology_iff.mpr ?_,
        isOpen_ultrafilterOptionTopology_iff.mpr (by simp), by simp, rfl, disjoint_compl_left⟩
      intro _
      have hmem : ({n}ᶜ : Set ℕ) ∈ Filter.cofinite := by simp
      exact Filter.mem_of_superset (hℱ hmem) fun k hk hkn ↦ hk (Option.some.inj hkn)
  | some m =>
    cases y with
    | none =>
      refine ⟨{some m}, {some m}ᶜ, isOpen_ultrafilterOptionTopology_iff.mpr (by simp),
        isOpen_ultrafilterOptionTopology_iff.mpr ?_, rfl, by simp, disjoint_compl_right⟩
      intro _
      have hmem : ({m}ᶜ : Set ℕ) ∈ Filter.cofinite := by simp
      exact Filter.mem_of_superset (hℱ hmem) fun k hk hkm ↦ hk (Option.some.inj hkm)
    | some n =>
      exact ⟨{some m}, {some n}, isOpen_ultrafilterOptionTopology_iff.mpr (by simp),
        isOpen_ultrafilterOptionTopology_iff.mpr (by simp), rfl, rfl,
        disjoint_singleton.mpr hne⟩

/-- `ultrafilterOptionTopology ℱ` has countable tightness for every ultrafilter $\mathcal{F}$ on
$\mathbb{N}$. -/
theorem isCountablyTight_ultrafilterOptionTopology (ℱ : Ultrafilter ℕ) :
    @IsCountablyTight (Option ℕ) (ultrafilterOptionTopology ℱ) := by
  let : TopologicalSpace (Option ℕ) := ultrafilterOptionTopology ℱ
  exact isCountablyTight_of_countable (Option ℕ)

/-- `ultrafilterOptionTopology ℱ` is not compact for any ultrafilter $\mathcal{F}$ on
$\mathbb{N}$. -/
theorem not_compactSpace_ultrafilterOptionTopology (ℱ : Ultrafilter ℕ) :
    ¬ @CompactSpace (Option ℕ) (ultrafilterOptionTopology ℱ) := by
  let : TopologicalSpace (Option ℕ) := ultrafilterOptionTopology ℱ
  intro hcomp
  let E : Set ℕ := {n : ℕ | n % 2 = 0}
  have hE_inf : E.Infinite :=
    infinite_of_injective_forall_mem (fun m₁ m₂ (h : 2 * m₁ = 2 * m₂) ↦ by omega)
      fun m ↦ by simp [E]
  have hEc_inf : Eᶜ.Infinite :=
    infinite_of_injective_forall_mem (fun m₁ m₂ (h : 2 * m₁ + 1 = 2 * m₂ + 1) ↦ by omega)
      fun m ↦ by simp [E]
  obtain ⟨A, hAℱ, hAc_inf⟩ : ∃ A : Set ℕ, A ∈ ℱ ∧ Aᶜ.Infinite := by
    rcases ℱ.mem_or_compl_mem E with hE | hEc
    · exact ⟨E, hE, hEc_inf⟩
    · exact ⟨Eᶜ, hEc, by simpa using hE_inf⟩
  let S : Set (Option ℕ) := Option.some '' Aᶜ
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_ultrafilterOptionTopology_iff]
    intro _
    refine Filter.mem_of_superset hAℱ fun n hnA hmem ↦ ?_
    rcases hmem with ⟨k, hkAc, hksome⟩
    exact hkAc (Option.some.inj hksome ▸ hnA)
  have hcov : S ⊆ ⋃ k : ↥Aᶜ, ({some k.val} : Set (Option ℕ)) := by
    rintro _ ⟨k, hk, rfl⟩
    exact mem_iUnion.mpr ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨t, ht⟩ :=
    hS_closed.isCompact.elim_finite_subcover (fun k : ↥Aᶜ ↦ ({some k.val} : Set (Option ℕ)))
      (fun _ ↦ isOpen_ultrafilterOptionTopology_iff.mpr (by simp)) hcov
  have hfin : Aᶜ.Finite :=
    (t.finite_toSet.image Subtype.val).subset fun k hk ↦ by
      rcases mem_iUnion₂.mp (ht ⟨k, hk, rfl⟩) with ⟨j, hjt, heq⟩
      have hkj : k = j.val := Option.some.inj (mem_singleton_iff.mp heq)
      exact hkj ▸ mem_image_of_mem Subtype.val hjt
  exact hAc_inf hfin

/-- For any nonprincipal ultrafilter $\mathcal{F}$ on $\mathbb{N}$
(`(ℱ : Filter ℕ) ≤ Filter.cofinite`), `ultrafilterOptionTopology ℱ` is not sequential, showing that
compactness cannot be omitted when passing from countable tightness to sequentiality. -/
theorem not_sequentialSpace_ultrafilterOptionTopology {ℱ : Ultrafilter ℕ}
    (hℱ : (ℱ : Filter ℕ) ≤ Filter.cofinite) :
    ¬ @SequentialSpace (Option ℕ) (ultrafilterOptionTopology ℱ) := by
  let : TopologicalSpace (Option ℕ) := ultrafilterOptionTopology ℱ
  intro hseq
  let S : Set (Option ℕ) := Set.range Option.some
  have hnot_closed : ¬ IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_ultrafilterOptionTopology_iff]
    intro hopen
    have hemp : ({n : ℕ | some n ∈ Sᶜ} : Set ℕ) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun n hn ↦ hn ⟨n, rfl⟩
    have hmem0 : (∅ : Set ℕ) ∈ (ℱ : Filter ℕ) := hemp ▸ hopen (by simp [S])
    exact ℱ.neBot.ne (empty_mem_iff_bot.mp hmem0)
  have hseq_closed : IsSeqClosed S := by
    intro u z hu huz
    classical
    choose v hv using hu
    by_cases hz : z = none
    · subst hz
      by_cases hfin : (range v).Finite
      · have hmem : (range v)ᶜ ∈ ℱ := hℱ hfin.compl_mem_cofinite
        let U : Set (Option ℕ) := {x | ∀ n, x = some n → n ∈ (range v)ᶜ}
        have hUo : IsOpen U := isOpen_ultrafilterOptionTopology_iff.mpr fun _ ↦
          Filter.mem_of_superset hmem fun n hn m hsn ↦ Option.some.inj hsn ▸ hn
        have h0U : none ∈ U := by simp [U]
        rcases (huz.eventually (hUo.mem_nhds h0U)).exists with ⟨k, hk⟩
        exact (hk (v k) (hv k).symm (mem_range_self k)).elim
      · have hinf : Infinite ↥(range v) := Set.infinite_coe_iff.mpr hfin
        let e : ℕ ↪ ↥(range v) := Infinite.natEmbedding ↥(range v)
        let C₁ : Set ℕ := range fun m : ℕ ↦ (e (2 * m)).val
        let C₂ : Set ℕ := range fun m : ℕ ↦ (e (2 * m + 1)).val
        have hdisj : Disjoint C₁ C₂ := by
          refine disjoint_left.mpr ?_
          rintro _ ⟨m₁, rfl⟩ ⟨m₂, heq⟩
          have hidx := e.injective (Subtype.ext heq)
          omega
        have hC₁_inf : C₁.Infinite :=
          infinite_range_of_injective fun m₁ m₂ h ↦ by
            have hidx := e.injective (Subtype.ext h)
            omega
        have hC₂_inf : C₂.Infinite :=
          infinite_range_of_injective fun m₁ m₂ h ↦ by
            have hidx := e.injective (Subtype.ext h)
            omega
        have hexists_tail : ∀ B : Set ℕ, B ⊆ range v → B.Infinite →
            ∀ N : ℕ, ∃ k ≥ N, v k ∈ B := by
          intro B hBv hBinf N
          have hnot_sub : ¬ B ⊆ v '' {k : ℕ | k < N} := fun hsub ↦
            hBinf (((Set.finite_lt_nat N).image v).subset hsub)
          rcases not_subset.mp hnot_sub with ⟨b, hbB, hbnot⟩
          rcases hBv hbB with ⟨k, rfl⟩
          exact ⟨k, le_of_not_gt fun hkN ↦ hbnot ⟨k, hkN, rfl⟩, hbB⟩
        rcases ℱ.mem_or_compl_mem C₁ with hC₁ | hC₁c
        · let U : Set (Option ℕ) := {x | ∀ n, x = some n → n ∈ C₁}
          have hUo : IsOpen U := isOpen_ultrafilterOptionTopology_iff.mpr fun _ ↦
            Filter.mem_of_superset hC₁ fun n hn _ hsn ↦ Option.some.inj hsn ▸ hn
          have h0U : none ∈ U := by simp [U]
          rcases Filter.eventually_atTop.mp (huz.eventually (hUo.mem_nhds h0U)) with ⟨N, hN⟩
          obtain ⟨k, hkN, hvk⟩ :=
            hexists_tail C₂ (range_subset_iff.mpr fun m ↦ (e (2 * m + 1)).property) hC₂_inf N
          exact (disjoint_left.mp hdisj (hN k hkN (v k) (hv k).symm) hvk).elim
        · let U : Set (Option ℕ) := {x | ∀ n, x = some n → n ∈ C₁ᶜ}
          have hUo : IsOpen U := isOpen_ultrafilterOptionTopology_iff.mpr fun _ ↦
            Filter.mem_of_superset hC₁c fun n hn _ hsn ↦ Option.some.inj hsn ▸ hn
          have h0U : none ∈ U := by simp [U]
          rcases Filter.eventually_atTop.mp (huz.eventually (hUo.mem_nhds h0U)) with ⟨N, hN⟩
          obtain ⟨k, hkN, hvk⟩ :=
            hexists_tail C₁ (range_subset_iff.mpr fun m ↦ (e (2 * m)).property) hC₁_inf N
          exact ((hN k hkN (v k) (hv k).symm) hvk).elim
    · cases z with
      | none => exact (hz rfl).elim
      | some n => exact ⟨n, rfl⟩
  exact hnot_closed hseq_closed.isClosed

end BaseCaseAndSharpness

end TopologicalSpace
