/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Instances.CantorSet
public import PaperLib.Topology.Dimension.InductiveDimension

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.Dimension.ZeroDimensional

/-!
# Hurewicz's Finite-Fiber Mapping Theorem

Hurewicz's theorem on dimension-raising continuous surjections from compact zero-dimensional
spaces: if `f : A → M` is a continuous surjection from a compact zero-dimensional space `A` onto a
Hausdorff space `M` (automatically compact and hence normal) such that every fiber `f ⁻¹' {y}` is
finite of cardinality at most `n`, then `HasCoveringDimLT M n` holds. Equivalently, whenever
`¬ HasCoveringDimLT M n` (in particular, whenever `(n : WithBot ℕ∞) ≤ coveringDim M`), there
exists a point `y : M` whose fiber contains at least `n + 1` distinct points of `A`.

## Main results

* `Topology.hasCoveringDimLT_of_zeroDimensionalSpace_of_ncard_preimage_le`,
  `Topology.hasCoveringDimLE_of_zeroDimensionalSpace_of_ncard_preimage_le`,
  `Topology.coveringDim_le_of_zeroDimensionalSpace_of_ncard_preimage_le`,
  `Topology.hasCoveringDimLT_of_totallyDisconnectedSpace_of_ncard_preimage_le`,
  `Topology.hasCoveringDimLE_of_totallyDisconnectedSpace_of_ncard_preimage_le`,
  `Topology.coveringDim_le_of_totallyDisconnectedSpace_of_ncard_preimage_le`: contrapositive
  covering dimension upper bounds from bounded finite fibers.
* `Topology.hurewicz_finite_fiber_of_zeroDimensionalSpace`,
  `Topology.hurewicz_finite_fiber_of_coveringDim_ge`,
  `Topology.exists_finset_fiber_of_zeroDimensionalSpace`,
  `Topology.hurewicz_finite_fiber_of_totallyDisconnectedSpace_of_not_hasCoveringDimLT`,
  `Topology.hurewicz_finite_fiber_of_totallyDisconnectedSpace`,
  `Topology.exists_finset_fiber_of_totallyDisconnectedSpace`: Hurewicz's finite-fiber theorem for
  compact zero-dimensional domains and compact Hausdorff totally disconnected domains.
* `Topology.zeroDimensionalSpace_cantorSet`, `Topology.zeroDimensionalSpace_of_subset_cantorSet`,
  `Topology.hurewicz_finite_fiber_cantorSet`, `Topology.exists_finset_fiber_cantorSet`:
  specializations to closed subsets of the ternary Cantor set `cantorSet`.
* `Topology.coveringDim_Icc_zero_one`, `Topology.exists_continuous_surjective_cantorSet_Icc`,
  `Topology.exists_finite_fiber_cantorSet_Icc`, `Topology.not_hurewicz_finite_fiber_bool`,
  `Topology.exists_nontrivial_compact_zeroDim_coveringDim_sharp`,
  `Topology.exists_nontrivial_compact_t2_not_zeroDim_no_two_fiber`,
  `Topology.exists_nontrivial_noncompact_zeroDim_t2_no_two_fiber`: positive and sharpness
  witnesses.

## References

* W. Hurewicz and H. Wallman, *Dimension Theory*, Princeton Mathematical Series, vol. 4,
  Princeton University Press, Princeton, NJ, 1941, doi:10.1515/9781400875665.
* R. Engelking, *Theory of Dimensions, Finite and Infinite*, Sigma Series in Pure Mathematics,
  vol. 10, Heldermann Verlag, Lemgo, 1995, ISBN 3-88538-010-2, Zbl 0872.54002.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9.
* Ivan Mitrofanov, *Total orders on compact metric spaces and covering dimension*,
  arXiv:2206.06099 (2022) (source licensed under CC BY 4.0).

## Tags

covering dimension, zero-dimensional space, Hurewicz theorem, finite-fiber map, Cantor set
-/

public section

namespace Topology

open Function Set

universe u v

/-! ### 1. Hurewicz's finite-fiber mapping theorem -/

section GeneralHurewicz

private lemma exists_inj_fin_of_not_finite_ncard_le {A : Type u} {s : Set A} {n : ℕ}
    (h : ¬ (s.Finite ∧ s.ncard ≤ n)) :
    ∃ x : Fin (n + 1) → A, Function.Injective x ∧ ∀ i : Fin (n + 1), x i ∈ s := by
  classical
  have hsub : ∃ t : Set A, t ⊆ s ∧ t.Finite ∧ t.ncard = n + 1 := by
    by_cases hs : s.Finite
    · have hlt : n + 1 ≤ s.ncard := Nat.succ_le_of_lt (not_le.mp fun hle ↦ h ⟨hs, hle⟩)
      obtain ⟨t, hts, htc⟩ := Set.exists_subset_card_eq hlt
      exact ⟨t, hts, hs.subset hts, htc⟩
    · exact (Set.not_finite.mp hs).exists_subset_ncard_eq (n + 1)
  obtain ⟨t, hts, htfin, htcard⟩ := hsub
  have hcard : htfin.toFinset.card = n + 1 := by
    rwa [← Set.ncard_eq_toFinset_card t htfin]
  let e : Fin (n + 1) ≃ htfin.toFinset :=
    (finCongr hcard.symm).trans htfin.toFinset.equivFin.symm
  refine ⟨fun i ↦ (e i).val, Subtype.coe_injective.comp e.injective, fun i ↦ ?_⟩
  exact hts (htfin.mem_toFinset.mp (e i).property)

private lemma exists_finset_of_inj_fin {A : Type u} {n : ℕ} {P : A → Prop}
    (h : ∃ x : Fin (n + 1) → A, Function.Injective x ∧ ∀ i : Fin (n + 1), P (x i)) :
    ∃ S : Finset A, S.card = n + 1 ∧ ∀ a ∈ S, P a := by
  classical
  obtain ⟨x, hx_inj, hxP⟩ := h
  refine ⟨Finset.univ.image x, ?_, fun a ha ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact hxP i

private lemma pairwise_disjoint_of_ncard_mem_le_one {A : Type u} {k : ℕ} {V : Fin k → Set A}
    (hVcard : ∀ a : A, {r : Fin k | a ∈ V r}.ncard ≤ 1) :
    Pairwise (Disjoint on V) := fun i j hij ↦
  Set.disjoint_left.mpr fun a hai haj ↦ by
    have hle := hVcard a
    have h2 : 2 ≤ {r : Fin k | a ∈ V r}.ncard := (Set.ncard_pair hij).symm.trans_le <|
      Set.ncard_le_ncard fun r hr ↦
        (mem_insert_iff.mp hr).elim (· ▸ hai) fun hj' ↦ (mem_singleton_iff.mp hj') ▸ haj
    omega

private lemma isClosed_of_pairwise_disjoint_isOpen_iUnion {A : Type u} [TopologicalSpace A]
    {k : ℕ} {V : Fin k → Set A} (hVo : ∀ i, IsOpen (V i)) (hVc : (⋃ i, V i) = univ)
    (hVdisj : Pairwise (Disjoint on V)) (i : Fin k) : IsClosed (V i) := by
  refine isOpen_compl_iff.mp ?_
  have hcompl : (V i)ᶜ = ⋃ (j : Fin k) (_ : j ≠ i), V j := Set.ext fun a ↦
    ⟨fun ha ↦ let ⟨j, haj⟩ := mem_iUnion.mp (hVc ▸ mem_univ a)
      mem_iUnion₂.mpr ⟨j, fun hji ↦ ha (hji ▸ haj), haj⟩,
    fun ha hai ↦ let ⟨j, hji, haj⟩ := mem_iUnion₂.mp ha
      Set.disjoint_left.mp (hVdisj hji) haj hai⟩
  exact hcompl ▸ isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hVo j

/-- **Hurewicz's dimension bound for finite-to-one maps**: if `f : A → M` is a continuous
surjection from a compact zero-dimensional space `A` onto a Hausdorff space `M` such that every
fiber `f ⁻¹' {y}` is finite of cardinality at most `n`, then `HasCoveringDimLT M n` holds. -/
theorem hasCoveringDimLT_of_zeroDimensionalSpace_of_ncard_preimage_le
    {A : Type u} {M : Type v} [TopologicalSpace A] [CompactSpace A] [ZeroDimensionalSpace A]
    [TopologicalSpace M] [T2Space M] {f : A → M} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) {n : ℕ}
    (hfin : ∀ y : M, (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard ≤ n) :
    HasCoveringDimLT M n := by
  classical
  -- Step 1: `M` is compact Hausdorff (hence normal) and `A` has covering dimension ≤ 0.
  have : CompactSpace M := hf_surj.compactSpace hf_cont
  have : NormalSpace M := inferInstance
  have hAdim : HasCoveringDimLT A 1 :=
    hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace A
  rw [hasCoveringDimLT_iff]
  intro k U hU_open hU_cov
  -- Step 2: Refine the pullback cover of `A` to a pairwise disjoint clopen cover `V`.
  obtain ⟨V, hVo, hVU, hVc, hVcard⟩ := hAdim k (fun i ↦ f ⁻¹' U i)
    (fun i ↦ (hU_open i).preimage hf_cont) (by rw [← preimage_iUnion, hU_cov, preimage_univ])
  have hVdisj : Pairwise (Disjoint on V) := pairwise_disjoint_of_ncard_mem_le_one hVcard
  have hVclosed : ∀ i : Fin k, IsClosed (V i) :=
    isClosed_of_pairwise_disjoint_isOpen_iUnion hVo hVc hVdisj
  -- Step 3: Push `V` forward to closed sets `F i = f '' V i ⊆ U i` of multiplicity ≤ n.
  let F : Fin k → Set M := fun i ↦ f '' V i
  have hFc : ∀ i : Fin k, IsClosed (F i) := fun i ↦
    ((hVclosed i).isCompact.image hf_cont).isClosed
  have hFU : ∀ i : Fin k, F i ⊆ U i := fun i ↦ image_subset_iff.mpr (hVU i)
  have hFcard : ∀ y : M, {i : Fin k | y ∈ F i}.ncard ≤ n := fun y ↦ by
    let S : Set (Fin k) := {i : Fin k | y ∈ F i}
    choose g hgV hgf using fun i : S ↦ (mem_image f (V i.val) y).mp i.property
    have hg_inj : Function.Injective g := fun i₁ i₂ heq ↦ Subtype.ext <| by
      by_contra hne
      exact Set.disjoint_left.mp (hVdisj hne) (hgV i₁) (heq ▸ hgV i₂)
    have hr_sub : range g ⊆ f ⁻¹' {y} := by
      rintro _ ⟨i, rfl⟩
      exact hgf i
    calc
      S.ncard = (univ : Set S).ncard := (Set.ncard_univ S |>.trans (Nat.card_coe_set_eq S)).symm
      _ = (range g).ncard := by
        rw [← image_univ, Set.ncard_image_of_injective univ hg_inj]
      _ ≤ (f ⁻¹' {y}).ncard := Set.ncard_le_ncard hr_sub (hfin y).1
      _ ≤ n := (hfin y).2
  -- Step 4: Swell the closed cover `F` to an open cover `G` inside `U` preserving multiplicity ≤ n.
  obtain ⟨G, hGo, hFG, hGclU, -, hGcard⟩ :=
    exists_open_swelling_of_isClosed hFc hU_open hFU hFcard
  refine ⟨G, hGo, fun i ↦ subset_closure.trans (hGclU i), eq_univ_of_forall fun y ↦ ?_, hGcard⟩
  obtain ⟨a, rfl⟩ := hf_surj y
  obtain ⟨i, hai⟩ := mem_iUnion.mp (hVc ▸ mem_univ a)
  exact mem_iUnion.mpr ⟨i, hFG i ⟨a, hai, rfl⟩⟩

/-- Dimension-at-most-`n` form of Hurewicz's theorem for maps with fibers of size at most
`n + 1`. -/
theorem hasCoveringDimLE_of_zeroDimensionalSpace_of_ncard_preimage_le
    {A : Type u} {M : Type v} [TopologicalSpace A] [CompactSpace A] [ZeroDimensionalSpace A]
    [TopologicalSpace M] [T2Space M] {f : A → M} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) {n : ℕ}
    (hfin : ∀ y : M, (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard ≤ n + 1) :
    HasCoveringDimLE M n :=
  hasCoveringDimLT_of_zeroDimensionalSpace_of_ncard_preimage_le hf_cont hf_surj hfin

/-- Covering-dimension bound `coveringDim M ≤ n` for continuous surjections from a compact
zero-dimensional space whose fibers all have cardinality at most `n + 1`. -/
theorem coveringDim_le_of_zeroDimensionalSpace_of_ncard_preimage_le
    {A : Type u} {M : Type v} [TopologicalSpace A] [CompactSpace A] [ZeroDimensionalSpace A]
    [TopologicalSpace M] [T2Space M] {f : A → M} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) {n : ℕ}
    (hfin : ∀ y : M, (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard ≤ n + 1) :
    coveringDim M ≤ n :=
  coveringDim_le_iff.mpr
    (hasCoveringDimLE_of_zeroDimensionalSpace_of_ncard_preimage_le hf_cont hf_surj hfin)

/-- **Hurewicz's finite-fiber mapping theorem**: if `f : A → M` is a continuous surjection
from a compact zero-dimensional space `A` onto a Hausdorff space `M` satisfying
`¬ HasCoveringDimLT M n`, then some fiber `f ⁻¹' {y}` contains at least `n + 1` distinct
points of `A`. -/
theorem hurewicz_finite_fiber_of_zeroDimensionalSpace
    {A : Type u} {M : Type v} [TopologicalSpace A] [CompactSpace A] [ZeroDimensionalSpace A]
    [TopologicalSpace M] [T2Space M] {f : A → M} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) {n : ℕ} (hn : ¬ HasCoveringDimLT M n) :
    ∃ y : M, ∃ x : Fin (n + 1) → A,
      Function.Injective x ∧ ∀ i : Fin (n + 1), f (x i) = y := by
  by_contra hnot
  have hfin : ∀ y : M, (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard ≤ n := fun y ↦ by
    by_contra hy
    exact hnot ⟨y, exists_inj_fin_of_not_finite_ncard_le hy⟩
  exact hn (hasCoveringDimLT_of_zeroDimensionalSpace_of_ncard_preimage_le hf_cont hf_surj hfin)

/-- **Hurewicz's finite-fiber mapping theorem** (`coveringDim` form): if
`(n : WithBot ℕ∞) ≤ coveringDim M` for a continuous surjection `f : A → M` from a compact
zero-dimensional space `A` onto a Hausdorff space `M`, then some point `y : M` has at least
`n + 1` preimages in `A`. -/
theorem hurewicz_finite_fiber_of_coveringDim_ge
    {A : Type u} {M : Type v} [TopologicalSpace A] [CompactSpace A] [ZeroDimensionalSpace A]
    [TopologicalSpace M] [T2Space M] {f : A → M} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) {n : ℕ} (hn : (n : WithBot ℕ∞) ≤ coveringDim M) :
    ∃ y : M, ∃ x : Fin (n + 1) → A,
      Function.Injective x ∧ ∀ i : Fin (n + 1), f (x i) = y :=
  hurewicz_finite_fiber_of_zeroDimensionalSpace hf_cont hf_surj
    (coveringDim_lt_iff.not.mp (not_lt_of_ge hn))

/-- `Finset`-fiber formulation of Hurewicz's finite-fiber theorem for compact zero-dimensional
domains. -/
theorem exists_finset_fiber_of_zeroDimensionalSpace
    {A : Type u} {M : Type v} [TopologicalSpace A] [CompactSpace A] [ZeroDimensionalSpace A]
    [TopologicalSpace M] [T2Space M] {f : A → M} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) {n : ℕ} (hn : (n : WithBot ℕ∞) ≤ coveringDim M) :
    ∃ y : M, ∃ S : Finset A, S.card = n + 1 ∧ ∀ a ∈ S, f a = y :=
  let ⟨y, hy⟩ := hurewicz_finite_fiber_of_coveringDim_ge hf_cont hf_surj hn
  ⟨y, exists_finset_of_inj_fin hy⟩

/-- **Hurewicz's dimension bound for compact Hausdorff totally disconnected domains**: if
`f : A → M` is a continuous surjection from a compact Hausdorff totally disconnected space `A`
onto a Hausdorff space `M` such that every fiber `f ⁻¹' {y}` is finite of cardinality at most `n`,
then `HasCoveringDimLT M n` holds. -/
theorem hasCoveringDimLT_of_totallyDisconnectedSpace_of_ncard_preimage_le
    {A : Type u} {M : Type v} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] [TopologicalSpace M] [T2Space M] {f : A → M}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) {n : ℕ}
    (hfin : ∀ y : M, (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard ≤ n) :
    HasCoveringDimLT M n := by
  have : ZeroDimensionalSpace A := zeroDimensionalSpace_iff_totallyDisconnectedSpace.mpr ‹_›
  exact hasCoveringDimLT_of_zeroDimensionalSpace_of_ncard_preimage_le hf_cont hf_surj hfin

/-- Dimension-at-most-`n` form of Hurewicz's theorem for compact Hausdorff totally disconnected
domains and maps with fibers of size at most `n + 1`. -/
theorem hasCoveringDimLE_of_totallyDisconnectedSpace_of_ncard_preimage_le
    {A : Type u} {M : Type v} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] [TopologicalSpace M] [T2Space M] {f : A → M}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) {n : ℕ}
    (hfin : ∀ y : M, (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard ≤ n + 1) :
    HasCoveringDimLE M n :=
  hasCoveringDimLT_of_totallyDisconnectedSpace_of_ncard_preimage_le hf_cont hf_surj hfin

/-- Covering-dimension bound `coveringDim M ≤ n` for continuous surjections from a compact
Hausdorff totally disconnected space whose fibers all have cardinality at most `n + 1`. -/
theorem coveringDim_le_of_totallyDisconnectedSpace_of_ncard_preimage_le
    {A : Type u} {M : Type v} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] [TopologicalSpace M] [T2Space M] {f : A → M}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) {n : ℕ}
    (hfin : ∀ y : M, (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard ≤ n + 1) :
    coveringDim M ≤ n :=
  coveringDim_le_iff.mpr
    (hasCoveringDimLE_of_totallyDisconnectedSpace_of_ncard_preimage_le hf_cont hf_surj hfin)

/-- **Hurewicz's finite-fiber mapping theorem** for compact Hausdorff totally disconnected domains:
if `f : A → M` is a continuous surjection onto a Hausdorff space `M` satisfying
`¬ HasCoveringDimLT M n`, then some fiber `f ⁻¹' {y}` contains at least `n + 1` distinct points. -/
theorem hurewicz_finite_fiber_of_totallyDisconnectedSpace_of_not_hasCoveringDimLT
    {A : Type u} {M : Type v} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] [TopologicalSpace M] [T2Space M] {f : A → M}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) {n : ℕ}
    (hn : ¬ HasCoveringDimLT M n) :
    ∃ y : M, ∃ x : Fin (n + 1) → A,
      Function.Injective x ∧ ∀ i : Fin (n + 1), f (x i) = y := by
  have : ZeroDimensionalSpace A := zeroDimensionalSpace_iff_totallyDisconnectedSpace.mpr ‹_›
  exact hurewicz_finite_fiber_of_zeroDimensionalSpace hf_cont hf_surj hn

/-- **Hurewicz's finite-fiber mapping theorem** for compact Hausdorff totally disconnected
domains: since every compact Hausdorff totally disconnected space is zero-dimensional, any
continuous surjection `f : A → M` onto a Hausdorff space `M` with
`(n : WithBot ℕ∞) ≤ coveringDim M` admits a fiber containing at least `n + 1` distinct points. -/
theorem hurewicz_finite_fiber_of_totallyDisconnectedSpace
    {A : Type u} {M : Type v} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] [TopologicalSpace M] [T2Space M] {f : A → M}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) {n : ℕ}
    (hn : (n : WithBot ℕ∞) ≤ coveringDim M) :
    ∃ y : M, ∃ x : Fin (n + 1) → A,
      Function.Injective x ∧ ∀ i : Fin (n + 1), f (x i) = y := by
  have : ZeroDimensionalSpace A := zeroDimensionalSpace_iff_totallyDisconnectedSpace.mpr ‹_›
  exact hurewicz_finite_fiber_of_coveringDim_ge hf_cont hf_surj hn

/-- `Finset`-fiber formulation of Hurewicz's theorem for compact Hausdorff totally disconnected
domains. -/
theorem exists_finset_fiber_of_totallyDisconnectedSpace
    {A : Type u} {M : Type v} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] [TopologicalSpace M] [T2Space M] {f : A → M}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) {n : ℕ}
    (hn : (n : WithBot ℕ∞) ≤ coveringDim M) :
    ∃ y : M, ∃ S : Finset A, S.card = n + 1 ∧ ∀ a ∈ S, f a = y :=
  let ⟨y, hy⟩ := hurewicz_finite_fiber_of_totallyDisconnectedSpace hf_cont hf_surj hn
  ⟨y, exists_finset_of_inj_fin hy⟩

end GeneralHurewicz

/-! ### 2. Specializations to closed subsets of the ternary Cantor set -/

section CantorSetSpecialization

/-- The ternary Cantor set `cantorSet` is zero-dimensional. -/
theorem zeroDimensionalSpace_cantorSet : ZeroDimensionalSpace cantorSet :=
  cantorSetHomeomorphNatToBool.isInducing.hasSmallInductiveDimensionLT zeroDimensionalSpace_cantor

/-- Every subset `A ⊆ cantorSet` of the ternary Cantor set is zero-dimensional. -/
theorem zeroDimensionalSpace_of_subset_cantorSet {A : Set ℝ} (hA_sub : A ⊆ cantorSet) :
    ZeroDimensionalSpace A :=
  have := zeroDimensionalSpace_cantorSet
  (IsEmbedding.inclusion hA_sub).isInducing.hasSmallInductiveDimensionLT this

/-- **Hurewicz's finite-fiber theorem on the Cantor set**: if `A ⊆ cantorSet` is closed in `ℝ` and
`f : A → M` is a continuous surjection onto a Hausdorff space `M` with
`(n : WithBot ℕ∞) ≤ coveringDim M`, then some fiber `f ⁻¹' {y}` contains at least `n + 1` distinct
points of `A`. -/
theorem hurewicz_finite_fiber_cantorSet {M : Type v} [TopologicalSpace M] [T2Space M]
    {A : Set ℝ} (hA_closed : IsClosed A) (hA_sub : A ⊆ cantorSet) {f : A → M}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) {n : ℕ}
    (hn : (n : WithBot ℕ∞) ≤ coveringDim M) :
    ∃ y : M, ∃ x : Fin (n + 1) → A,
      Function.Injective x ∧ ∀ i : Fin (n + 1), f (x i) = y := by
  have : CompactSpace A :=
    isCompact_iff_compactSpace.mp (isCompact_cantorSet.of_isClosed_subset hA_closed hA_sub)
  have : ZeroDimensionalSpace A := zeroDimensionalSpace_of_subset_cantorSet hA_sub
  exact hurewicz_finite_fiber_of_coveringDim_ge hf_cont hf_surj hn

/-- `Finset`-fiber formulation of Hurewicz's theorem for closed subsets of `cantorSet`. -/
theorem exists_finset_fiber_cantorSet {M : Type v} [TopologicalSpace M] [T2Space M]
    {A : Set ℝ} (hA_closed : IsClosed A) (hA_sub : A ⊆ cantorSet) {f : A → M}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) {n : ℕ}
    (hn : (n : WithBot ℕ∞) ≤ coveringDim M) :
    ∃ y : M, ∃ S : Finset A, S.card = n + 1 ∧ ∀ a ∈ S, f a = y :=
  let ⟨y, hy⟩ := hurewicz_finite_fiber_cantorSet hA_closed hA_sub hf_cont hf_surj hn
  ⟨y, exists_finset_of_inj_fin hy⟩

end CantorSetSpecialization

/-! ### 3. Positive and sharpness witnesses -/

section Witnesses

private noncomputable def iccZeroOneHomeomorphUnitCubePiOne :
    Icc (0 : ℝ) 1 ≃ₜ Icc (0 : Fin 1 → ℝ) 1 where
  toFun x := ⟨fun _ ↦ x.val, fun _ ↦ x.property.1, fun _ ↦ x.property.2⟩
  invFun x := ⟨x.val 0, x.property.1 0, x.property.2 0⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
  continuous_toFun :=
    (continuous_pi fun _ ↦ continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((continuous_apply 0).comp continuous_subtypeVal).subtype_mk _

private lemma not_exists_two_point_fiber_of_injective {A M : Type*} {f : A → M}
    (hf : Function.Injective f) :
    ¬ ∃ y : M, ∃ x : Fin 2 → A, Function.Injective x ∧ ∀ i : Fin 2, f (x i) = y := by
  rintro ⟨_, x, hx_inj, hx_eq⟩
  exact absurd (hx_inj (hf ((hx_eq 0).trans (hx_eq 1).symm))) (by decide)

/-- The closed unit interval `Icc (0 : ℝ) 1` has Lebesgue covering dimension `1`. -/
theorem coveringDim_Icc_zero_one : coveringDim (Icc (0 : ℝ) 1) = 1 := by
  rw [iccZeroOneHomeomorphUnitCubePiOne.coveringDim_congr, coveringDim_unitCube_pi 1, Nat.cast_one]

/-- There exists an explicit continuous surjection from `cantorSet` onto `Icc (0 : ℝ) 1`. -/
theorem exists_continuous_surjective_cantorSet_Icc :
    ∃ f : cantorSet → Icc (0 : ℝ) 1, Continuous f ∧ Function.Surjective f := by
  let g : (ℕ → Bool) → (ℕ → Fin 2) := fun b i ↦ cond (b i) 1 0
  have hg_cont : Continuous g := continuous_pi fun i ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ cond b (1 : Fin 2) 0)).comp
      (continuous_apply i)
  let f : cantorSet → Icc (0 : ℝ) 1 := fun a ↦
    ⟨Real.ofDigits (g (cantorSetHomeomorphNatToBool a)),
      Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  refine ⟨f, ?_, fun y ↦ ?_⟩
  · exact (Real.continuous_ofDigits.comp
      (hg_cont.comp cantorSetHomeomorphNatToBool.continuous)).subtype_mk _
  · obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn (by norm_num : (1 : ℕ) < 2) y.property
    let b : ℕ → Bool := fun i ↦ decide (d i = 1)
    have hgb : g b = d := funext fun i ↦ by
      match h : d i with
      | ⟨0, _⟩ => simp [g, b, h]
      | ⟨1, _⟩ => simp [g, b, h]
    refine ⟨cantorSetHomeomorphNatToBool.symm b, Subtype.ext ?_⟩
    simp [f, hgb, hd]

/-- Positive witness: there exists a continuous surjection `f : cantorSet → Icc (0 : ℝ) 1`,
and every such map has a fiber containing at least two distinct points of `cantorSet`. -/
theorem exists_finite_fiber_cantorSet_Icc :
    (∃ f : cantorSet → Icc (0 : ℝ) 1, Continuous f ∧ Function.Surjective f) ∧
      ∀ f : cantorSet → Icc (0 : ℝ) 1, Continuous f → Function.Surjective f →
        ∃ y : Icc (0 : ℝ) 1, ∃ x : Fin 2 → cantorSet,
          Function.Injective x ∧ ∀ i : Fin 2, f (x i) = y := by
  refine ⟨exists_continuous_surjective_cantorSet_Icc, fun f hf_cont hf_surj ↦ ?_⟩
  exact hurewicz_finite_fiber_cantorSet isClosed_cantorSet Subset.rfl hf_cont hf_surj
    (by rw [coveringDim_Icc_zero_one]; rfl)

/-- Sharpness witness on `Bool`: `Bool` is a nontrivial compact Hausdorff zero-dimensional space
with `coveringDim Bool = 0`, and the identity map fails the `n = 1` two-point fiber conclusion,
confirming that the hypothesis `(n : WithBot ℕ∞) ≤ coveringDim M` is tight. -/
theorem not_hurewicz_finite_fiber_bool :
    Nontrivial Bool ∧ CompactSpace Bool ∧ T2Space Bool ∧ ZeroDimensionalSpace Bool ∧
      coveringDim Bool = 0 ∧ Continuous (id : Bool → Bool) ∧
      Function.Surjective (id : Bool → Bool) ∧
      ¬ ∃ y : Bool, ∃ x : Fin 2 → Bool, Function.Injective x ∧ ∀ i : Fin 2, id (x i) = y :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    coveringDim_eq_zero_of_discreteTopology Bool, continuous_id, surjective_id,
    not_exists_two_point_fiber_of_injective injective_id⟩

/-- Existential sharpness witness for the dimension bound `(n : WithBot ℕ∞) ≤ coveringDim M`:
there exist nontrivial compact Hausdorff zero-dimensional spaces `A, M` and a continuous surjection
`f : A → M` with `coveringDim M = 0` failing the `n = 1` fiber-size-`2` conclusion. -/
theorem exists_nontrivial_compact_zeroDim_coveringDim_sharp :
    ∃ (A : Type) (_ : TopologicalSpace A) (M : Type) (_ : TopologicalSpace M) (f : A → M),
      Nontrivial A ∧ CompactSpace A ∧ T2Space A ∧ ZeroDimensionalSpace A ∧
      Nontrivial M ∧ CompactSpace M ∧ T2Space M ∧ coveringDim M = 0 ∧
      Continuous f ∧ Function.Surjective f ∧
      ¬ ∃ y : M, ∃ x : Fin 2 → A, Function.Injective x ∧ ∀ i : Fin 2, f (x i) = y :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := not_hurewicz_finite_fiber_bool
  ⟨Bool, inferInstance, Bool, inferInstance, id, h1, h2, h3, h4, h1, h2, h3, h5, h6, h7, h8⟩

/-- Sharpness witness for `ZeroDimensionalSpace` and `TotallyDisconnectedSpace`: on
`Icc (0 : ℝ) 1`, which is nontrivial, compact, Hausdorff, and satisfies
`(1 : WithBot ℕ∞) ≤ coveringDim (Icc (0 : ℝ) 1)` yet is not zero-dimensional, the identity map is
continuous and surjective without any two-point fiber. -/
theorem exists_nontrivial_compact_t2_not_zeroDim_no_two_fiber :
    ∃ (A : Type) (_ : TopologicalSpace A) (M : Type) (_ : TopologicalSpace M) (f : A → M),
      Nontrivial A ∧ CompactSpace A ∧ T2Space A ∧ ¬ ZeroDimensionalSpace A ∧
      ¬ TotallyDisconnectedSpace A ∧ CompactSpace M ∧ T2Space M ∧
      (1 : WithBot ℕ∞) ≤ coveringDim M ∧ Continuous f ∧ Function.Surjective f ∧
      ¬ ∃ y : M, ∃ x : Fin 2 → A, Function.Injective x ∧ ∀ i : Fin 2, f (x i) = y := by
  have hnt : Nontrivial (Icc (0 : ℝ) 1) :=
    ⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  have hnotz : ¬ ZeroDimensionalSpace (Icc (0 : ℝ) 1) := fun hz ↦ by
    have h0 : coveringDim (Icc (0 : ℝ) 1) ≤ 0 := coveringDim_le_iff.mpr
      (hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace (Icc (0 : ℝ) 1))
    rw [coveringDim_Icc_zero_one] at h0
    exact not_le_of_gt (by decide : (0 : WithBot ℕ∞) < 1) h0
  have hnottd : ¬ TotallyDisconnectedSpace (Icc (0 : ℝ) 1) := fun htd ↦
    hnotz (zeroDimensionalSpace_iff_totallyDisconnectedSpace.mpr htd)
  exact ⟨Icc (0 : ℝ) 1, inferInstance, Icc (0 : ℝ) 1, inferInstance, id,
    hnt, inferInstance, inferInstance, hnotz, hnottd, inferInstance, inferInstance,
    by rw [coveringDim_Icc_zero_one], continuous_id, surjective_id,
    not_exists_two_point_fiber_of_injective injective_id⟩

/-- Sharpness witness for `CompactSpace`: equipping `Icc (0 : ℝ) 1` with the discrete topology
yields a nontrivial Hausdorff zero-dimensional totally disconnected noncompact space `A` admitting
a continuous bijection onto `Icc (0 : ℝ) 1` (`coveringDim (Icc (0 : ℝ) 1) = 1`) with no two-point
fiber. -/
theorem exists_nontrivial_noncompact_zeroDim_t2_no_two_fiber :
    ∃ (A : Type) (tA : TopologicalSpace A),
      Nontrivial A ∧ @T2Space A tA ∧ @ZeroDimensionalSpace A tA ∧
      @TotallyDisconnectedSpace A tA ∧ ¬ @CompactSpace A tA ∧
      ∃ (M : Type) (tM : TopologicalSpace M) (f : A → M),
        @CompactSpace M tM ∧ @T2Space M tM ∧ (1 : WithBot ℕ∞) ≤ @coveringDim M tM ∧
        @Continuous A M tA tM f ∧ Function.Surjective f ∧
        ¬ ∃ y : M, ∃ x : Fin 2 → A, Function.Injective x ∧ ∀ i : Fin 2, f (x i) = y := by
  let A := WithTopology (Icc (0 : ℝ) 1) ⊥
  have hdisc : DiscreteTopology A := ⟨rfl⟩
  have hnt : Nontrivial A :=
    ⟨WithTopology.toTopology ⊥ ⟨0, le_rfl, zero_le_one⟩,
      WithTopology.toTopology ⊥ ⟨1, zero_le_one, le_rfl⟩,
      fun h ↦ zero_ne_one
        (congrArg (fun z : A ↦ (WithTopology.ofTopology z : Icc (0 : ℝ) 1).val) h)⟩
  have hnotcomp : ¬ CompactSpace A := fun hcomp ↦ by
    have hfin : Finite A := finite_of_compact_of_discrete
    have hfinI : Finite (Icc (0 : ℝ) 1) :=
      Finite.of_equiv A (WithTopology.equiv (Icc (0 : ℝ) 1) ⊥)
    exact (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).to_subtype.false
  let f : A → Icc (0 : ℝ) 1 := WithTopology.ofTopology
  exact ⟨A, inferInstance, hnt, inferInstance, inferInstance, inferInstance, hnotcomp,
    Icc (0 : ℝ) 1, inferInstance, f, inferInstance, inferInstance,
    by rw [coveringDim_Icc_zero_one], continuous_of_discreteTopology,
    fun y ↦ ⟨WithTopology.toTopology ⊥ y, rfl⟩,
    not_exists_two_point_fiber_of_injective (WithTopology.ofTopology_injective ⊥)⟩

end Witnesses

end Topology
