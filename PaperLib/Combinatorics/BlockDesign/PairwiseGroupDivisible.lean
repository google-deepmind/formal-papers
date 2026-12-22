/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.BlockDesign.SetGroupDivisible
public import PaperLib.Combinatorics.BlockDesign.GroupDivisible
public import PaperLib.Combinatorics.BlockDesign.SteinerTriple

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed-Type Group Divisible Designs, Combinatorial Bridges, and Counting

Compatibility layer and matrix/BIBD bridges factoring mixed-type pairwise $k$-group divisible
designs (`BlockDesign.IsPairwiseGDD`, `BlockDesign.IsGDDOfType`, `BlockDesign.ExistsGDD`) and
group partitions (`BlockDesign.IsGroupPartition`) onto the canonical `Finset (Finset X)` GDD
carrier (`BlockDesign.IsParallelClass`, `BlockDesign.IsUniformSetGDD`, `BlockDesign.groupType`)
in `PaperLib.Combinatorics.BlockDesign.SetGroupDivisible`, together with bidirectional bridges to
uniform matrix GDDs (`BlockDesign.IsGroupDivisibleDesign`) and nontrivial witnesses on `Fin 6`.

## Main declarations

- **Group partitions (`BlockDesign`)**:
  - `BlockDesign.IsGroupPartition`, `BlockDesign.isGroupPartition_iff_isParallelClass`,
    `BlockDesign.IsGroupPartition.sum_card_eq`, `BlockDesign.isGroupPartition_fibersFinset`.
- **Pairwise $k$-GDDs & transport (`BlockDesign`)**:
  - `BlockDesign.IsPairwiseGDD`, `BlockDesign.isPairwiseGDD_iff_isUniformSetGDD`,
    `BlockDesign.IsGDDOfType`, `BlockDesign.isGDDOfType_iff_isUniformSetGDD`,
    `BlockDesign.IsGDDOfType.card_points`, `BlockDesign.ExistsGDD`, `Equiv.isPairwiseGDD_map_iff`,
    `Equiv.isGDDOfType_map_iff`, `BlockDesign.existsGDD_iff_exists_fin`,
    `BlockDesign.ExistsGDD.of_isGDDOfType`, `BlockDesign.existsGDD_iff_exists_type`.
- **Bridges (`BlockDesign`)**:
  - `BlockDesign.IsGDDOfType.isBIBD_of_replicate_one`,
    `BlockDesign.IsGDDOfType.isSteinerTriple_of_replicate_one`,
    `BlockDesign.isGDDOfType_replicate_one_of_isBIBD`,
    `BlockDesign.IsUniformSetGDD.toMatrixGDD`, `BlockDesign.IsGDDOfType.toMatrixGDD`,
    `BlockDesign.IsGroupDivisibleDesign.toIsUniformSetGDD`,
    `BlockDesign.IsGroupDivisibleDesign.toIsGDDOfType`.
- **Counting & characterizations (`BlockDesign`)**:
  - `BlockDesign.IsGroupPartition.two_mul_card_crossGroupPairs`,
    `BlockDesign.IsPairwiseGDD.card_filter_mem_mul_eq`,
    `BlockDesign.IsPairwiseGDD.card_blocks_mul_choose_two`,
    `BlockDesign.isPairwiseGDD_of_card_eq`, `BlockDesign.isPairwiseGDD_of_pairMap_inj`.
- **Witnesses (`BlockDesign`)**:
  - `BlockDesign.threeGDDTwoThreeGroups`, `BlockDesign.threeGDDTwoThreeBlocks`,
    `BlockDesign.isGDDOfType_threeGDDTwoThree`, `BlockDesign.not_isPairwiseGDD_empty`,
    `BlockDesign.exists_nontrivial_isGDDOfType`, `BlockDesign.exists_nontrivial_not_isPairwiseGDD`.

## References

* Anthony D. Forbes, *Group divisible designs with block size five: direct constructions*,
  arXiv:2211.14124 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace BlockDesign

section GroupPartition

variable {V : Type*}

/-- A finite family `groups : Finset (Finset V)` is a *group partition* of `V` if it is a
parallel class (`BlockDesign.IsParallelClass`) on `V`. -/
@[expose] def IsGroupPartition (groups : Finset (Finset V)) : Prop :=
  IsParallelClass groups

/-- Equivalence between `BlockDesign.IsGroupPartition` and `BlockDesign.IsParallelClass`. -/
@[grind =]
lemma isGroupPartition_iff_isParallelClass (groups : Finset (Finset V)) :
    IsGroupPartition groups ↔ IsParallelClass groups := Iff.rfl

/-- Characterization of `BlockDesign.IsGroupPartition` via nonempty groups and unique membership. -/
@[grind =]
lemma isGroupPartition_iff (groups : Finset (Finset V)) :
    IsGroupPartition groups ↔
      (∀ H ∈ groups, H.Nonempty) ∧ ∀ x : V, ∃! H, H ∈ groups ∧ x ∈ H := by
  rw [isGroupPartition_iff_isParallelClass, isParallelClass_iff_forall]
  refine ⟨fun ⟨hne, hdisj, hex⟩ ↦ ⟨hne, fun x ↦ ?_⟩, fun ⟨hne, huniq⟩ ↦ ⟨hne, ?_, ?_⟩⟩
  · exact (isParallelClass_iff_forall.mpr ⟨hne, hdisj, hex⟩).existsUnique_mem x
  · intro H₁ hH₁ H₂ hH₂ hne'
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne' ((huniq x).unique ⟨hH₁, hx₁⟩ ⟨hH₂, hx₂⟩)
  · intro x
    obtain ⟨H, hH, _⟩ := huniq x
    exact ⟨H, hH⟩

/-- Definitional unfolding of `BlockDesign.IsGroupPartition`. -/
lemma isGroupPartition_def (groups : Finset (Finset V)) :
    IsGroupPartition groups =
      ((∀ H ∈ groups, H.Nonempty) ∧ ∀ x : V, ∃! H, H ∈ groups ∧ x ∈ H) :=
  propext (isGroupPartition_iff groups)

lemma IsGroupPartition.sameGroup_refl {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) (x : V) : sameGroup groups x x :=
  IsParallelClass.sameGroup_refl hp x

lemma IsGroupPartition.sameGroup_trans {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) {x y z : V}
    (hxy : sameGroup groups x y) (hyz : sameGroup groups y z) : sameGroup groups x z :=
  IsParallelClass.sameGroup_trans hp hxy hyz

lemma IsGroupPartition.eq_of_mem_of_mem {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) {H₁ H₂ : Finset V}
    (hH₁ : H₁ ∈ groups) (hH₂ : H₂ ∈ groups) {x : V} (hx₁ : x ∈ H₁) (hx₂ : x ∈ H₂) :
    H₁ = H₂ :=
  IsParallelClass.eq_of_mem hp hH₁ hH₂ hx₁ hx₂

lemma IsGroupPartition.disjoint {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) {H₁ H₂ : Finset V}
    (hH₁ : H₁ ∈ groups) (hH₂ : H₂ ∈ groups) (hne : H₁ ≠ H₂) : Disjoint H₁ H₂ :=
  hp.2.1 hH₁ hH₂ hne

lemma IsGroupPartition.sum_card_eq [Fintype V] {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) : ∑ H ∈ groups, #H = Fintype.card V :=
  IsParallelClass.sum_card_eq hp

lemma IsGroupPartition.sum_map_card_eq [Fintype V] {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) : (groups.val.map Finset.card).sum = Fintype.card V :=
  hp.sum_card_eq

lemma isGroupPartition_fibersFinset {ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    [DecidableEq ι] {f : V → ι} (hsurj : Function.Surjective f) :
    IsGroupPartition (fibersFinset f) :=
  isParallelClass_fibersFinset hsurj

end GroupPartition

section GDDTypeAndDefs

/-- A pair `(groups, blocks)` of finite subset families on `V` is a *pairwise $k$-group divisible
design* (`BlockDesign.IsPairwiseGDD`) when `groups` partitions `V`, `blocks` is nonempty, every
block has cardinality `k`, no two distinct points in the same group share a block, and every pair
of points from distinct groups lies in a unique block. -/
class IsPairwiseGDD {V : Type*} (k : ℕ) (groups blocks : Finset (Finset V)) : Prop where
  /-- The groups partition `V`. -/
  partition : IsGroupPartition groups
  /-- The block collection is nonempty. -/
  blocks_nonempty : blocks.Nonempty
  /-- Every block has cardinality `k`. -/
  card_block_eq : ∀ B ∈ blocks, #B = k
  /-- No two distinct elements of the same group belong to a common block. -/
  no_sameGroup_pair : ∀ ⦃x y : V⦄, sameGroup groups x y → x ≠ y →
    ∀ B ∈ blocks, ¬ (x ∈ B ∧ y ∈ B)
  /-- Every pair of elements from distinct groups belongs to a unique block. -/
  existsUnique_block : ∀ ⦃x y : V⦄, ¬ sameGroup groups x y →
    ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B

/-- Explicit characterization of `BlockDesign.IsPairwiseGDD`. -/
@[grind =]
lemma isPairwiseGDD_iff {V : Type*} (k : ℕ) (groups blocks : Finset (Finset V)) :
    IsPairwiseGDD k groups blocks ↔
      IsGroupPartition groups ∧ blocks.Nonempty ∧ (∀ B ∈ blocks, #B = k) ∧
        (∀ ⦃x y : V⦄, sameGroup groups x y → x ≠ y → ∀ B ∈ blocks, ¬ (x ∈ B ∧ y ∈ B)) ∧
        (∀ ⦃x y : V⦄, ¬ sameGroup groups x y → ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B) :=
  ⟨fun h ↦ ⟨h.partition, h.blocks_nonempty, h.card_block_eq, h.no_sameGroup_pair,
    h.existsUnique_block⟩,
   fun ⟨hp, hne, hk, hno, hu⟩ ↦ ⟨hp, hne, hk, hno, hu⟩⟩

/-- Equivalence between `BlockDesign.IsPairwiseGDD` and `BlockDesign.IsUniformSetGDD` with
nonempty `blocks`. -/
@[grind =]
lemma isPairwiseGDD_iff_isUniformSetGDD {V : Type*} (k : ℕ) (groups blocks : Finset (Finset V)) :
    IsPairwiseGDD k groups blocks ↔ IsUniformSetGDD k groups blocks ∧ blocks.Nonempty := by
  rw [isPairwiseGDD_iff, isUniformSetGDD_iff_sameGroup, isGroupPartition_iff_isParallelClass]
  tauto

/-- Forget block nonemptiness to view a pairwise $k$-GDD as a uniform $k$-GDD. -/
lemma IsPairwiseGDD.toIsUniformSetGDD {V : Type*} {k : ℕ} {groups blocks : Finset (Finset V)}
    (h : IsPairwiseGDD k groups blocks) : IsUniformSetGDD k groups blocks :=
  (isPairwiseGDD_iff_isUniformSetGDD k groups blocks |>.mp h).1

/-- A `k`-GDD has *type* `groupSizes : Multiset ℕ` when the multiset of group cardinalities
(`BlockDesign.groupType`) equals `groupSizes`. -/
@[expose] def IsGDDOfType {V : Type*} (k : ℕ) (groupSizes : Multiset ℕ)
    (groups blocks : Finset (Finset V)) : Prop :=
  IsPairwiseGDD k groups blocks ∧ groupType groups = groupSizes

lemma isGDDOfType_def {V : Type*} (k : ℕ) (groupSizes : Multiset ℕ)
    (groups blocks : Finset (Finset V)) :
    IsGDDOfType k groupSizes groups blocks =
      (IsPairwiseGDD k groups blocks ∧ groups.val.map Finset.card = groupSizes) := rfl

@[grind =]
lemma isGDDOfType_iff {V : Type*} (k : ℕ) (groupSizes : Multiset ℕ)
    (groups blocks : Finset (Finset V)) :
    IsGDDOfType k groupSizes groups blocks ↔
      IsPairwiseGDD k groups blocks ∧ groups.val.map Finset.card = groupSizes := Iff.rfl

/-- Characterization of `BlockDesign.IsGDDOfType` in terms of `BlockDesign.IsUniformSetGDD` and
`BlockDesign.groupType`. -/
lemma isGDDOfType_iff_isUniformSetGDD {V : Type*} (k : ℕ) (groupSizes : Multiset ℕ)
    (groups blocks : Finset (Finset V)) :
    IsGDDOfType k groupSizes groups blocks ↔
      IsUniformSetGDD k groups blocks ∧ blocks.Nonempty ∧ groupType groups = groupSizes := by
  rw [isGDDOfType_iff, isPairwiseGDD_iff_isUniformSetGDD, and_assoc]; rfl

/-- Forget block nonemptiness and type equality to view `IsGDDOfType` as `IsUniformSetGDD`. -/
lemma IsGDDOfType.toIsUniformSetGDD {V : Type*} {k : ℕ} {groupSizes : Multiset ℕ}
    {groups blocks : Finset (Finset V)} (h : IsGDDOfType k groupSizes groups blocks) :
    IsUniformSetGDD k groups blocks := h.1.toIsUniformSetGDD

lemma IsGDDOfType.card_points {V : Type*} [Fintype V] {k : ℕ} {groupSizes : Multiset ℕ}
    {groups blocks : Finset (Finset V)} (h : IsGDDOfType k groupSizes groups blocks) :
    Fintype.card V = groupSizes.sum := by
  rw [← h.2, h.1.partition.sum_groupType_eq_card]

/-- Existence of a `k`-GDD of type `groupSizes` on some finite ground set. -/
@[expose] def ExistsGDD (k : ℕ) (groupSizes : Multiset ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (groups blocks : Finset (Finset V)),
    IsGDDOfType k groupSizes groups blocks

lemma existsGDD_def (k : ℕ) (groupSizes : Multiset ℕ) :
    ExistsGDD k groupSizes =
      (∃ (V : Type) (_ : Fintype V) (groups blocks : Finset (Finset V)),
        IsGDDOfType k groupSizes groups blocks) := rfl

lemma existsGDD_iff (k : ℕ) (groupSizes : Multiset ℕ) :
    ExistsGDD k groupSizes ↔
      ∃ (V : Type) (_ : Fintype V) (groups blocks : Finset (Finset V)),
        IsGDDOfType k groupSizes groups blocks := Iff.rfl

end GDDTypeAndDefs

end BlockDesign

namespace Equiv

open BlockDesign

section EquivTransport

variable {V W : Type*}

private lemma finsetCongr_eq_mapEmbedding (e : V ≃ W) :
    e.finsetCongr.toEmbedding = (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
  ext s; simp

/-- Transport of a group partition along a bijection `e : V ≃ W`. -/
lemma isGroupPartition_map (e : V ≃ W) {groups : Finset (Finset V)}
    (hp : IsGroupPartition groups) :
    IsGroupPartition (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) := by
  rw [← finsetCongr_eq_mapEmbedding]
  exact hp.map e

/-- Transport of `BlockDesign.IsGroupPartition` along an equivalence `e : V ≃ W`. -/
@[simp, grind =]
theorem isGroupPartition_map_iff (e : V ≃ W) {groups : Finset (Finset V)} :
    IsGroupPartition (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) ↔
      IsGroupPartition groups := by
  rw [← finsetCongr_eq_mapEmbedding]
  exact isParallelClass_map_iff e

/-- Transport of `BlockDesign.sameGroup` along an equivalence `e : V ≃ W`. -/
@[simp, grind =]
theorem sameGroup_map_iff (e : V ≃ W) {groups : Finset (Finset V)} (x y : V) :
    sameGroup (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) (e x) (e y) ↔
      sameGroup groups x y := by
  rw [← finsetCongr_eq_mapEmbedding]
  exact sameGroup_map e x y

/-- Transport of a pairwise `k`-GDD along a bijection `e : V ≃ W`. -/
lemma isPairwiseGDD_map (e : V ≃ W) {k : ℕ} {groups blocks : Finset (Finset V)}
    (h : IsPairwiseGDD k groups blocks) :
    IsPairwiseGDD k
      (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding)
      (blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) := by
  rw [← finsetCongr_eq_mapEmbedding, isPairwiseGDD_iff_isUniformSetGDD]
  exact ⟨h.toIsUniformSetGDD.map e, h.blocks_nonempty.map⟩

/-- Transport of `BlockDesign.IsPairwiseGDD` along an equivalence `e : V ≃ W`. -/
@[simp, grind =]
theorem isPairwiseGDD_map_iff (e : V ≃ W) {k : ℕ}
    {groups blocks : Finset (Finset V)} :
    IsPairwiseGDD k
        (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding)
        (blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) ↔
      IsPairwiseGDD k groups blocks := by
  rw [← finsetCongr_eq_mapEmbedding, isPairwiseGDD_iff_isUniformSetGDD,
    isPairwiseGDD_iff_isUniformSetGDD, isUniformSetGDD_map_iff, Finset.map_nonempty]

/-- Transport of `BlockDesign.IsGDDOfType` along an equivalence `e : V ≃ W`. -/
@[simp, grind =]
theorem isGDDOfType_map_iff (e : V ≃ W) {k : ℕ}
    {groupSizes : Multiset ℕ} {groups blocks : Finset (Finset V)} :
    IsGDDOfType k groupSizes
        (groups.map (Finset.mapEmbedding e.toEmbedding).toEmbedding)
        (blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) ↔
      IsGDDOfType k groupSizes groups blocks := by
  rw [← finsetCongr_eq_mapEmbedding, isGDDOfType_iff_isUniformSetGDD,
    isGDDOfType_iff_isUniformSetGDD, isUniformSetGDD_map_iff, Finset.map_nonempty,
    groupType_map]

end EquivTransport

end Equiv

namespace BlockDesign

section ExistsTransport

/-- Any finite ground set in an arbitrary universe carrying a `k`-GDD of type `groupSizes`
witnesses `BlockDesign.ExistsGDD k groupSizes`. -/
theorem ExistsGDD.of_isGDDOfType {V : Type*} [Finite V] {k : ℕ} {groupSizes : Multiset ℕ}
    {groups blocks : Finset (Finset V)} (h : IsGDDOfType k groupSizes groups blocks) :
    ExistsGDD k groupSizes := by
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin groupSizes.sum := Fintype.equivFinOfCardEq h.card_points
  exact ⟨Fin groupSizes.sum, inferInstance, _, _, (e.isGDDOfType_map_iff).mpr h⟩

/-- Existence of a `k`-GDD of type `groupSizes` is equivalent to existence on
`Fin groupSizes.sum`. -/
theorem existsGDD_iff_exists_fin (k : ℕ) (groupSizes : Multiset ℕ) :
    ExistsGDD k groupSizes ↔
      ∃ (groups blocks : Finset (Finset (Fin groupSizes.sum))),
        IsGDDOfType k groupSizes groups blocks := by
  constructor
  · rintro ⟨V, hFV, groups, blocks, hGDD⟩
    have hcard : Fintype.card V = groupSizes.sum := hGDD.card_points
    let e : V ≃ Fin groupSizes.sum := Fintype.equivFinOfCardEq hcard
    exact ⟨_, _, (e.isGDDOfType_map_iff).mpr hGDD⟩
  · rintro ⟨groups, blocks, hGDD⟩
    exact ⟨Fin groupSizes.sum, inferInstance, groups, blocks, hGDD⟩

/-- Existence of a `k`-GDD of type `groupSizes` is equivalent to existence on a finite ground set
in an arbitrary universe `Type u`. -/
theorem existsGDD_iff_exists_type.{u} (k : ℕ) (groupSizes : Multiset ℕ) :
    ExistsGDD k groupSizes ↔
      ∃ (V : Type u) (_ : Fintype V) (groups blocks : Finset (Finset V)),
        IsGDDOfType k groupSizes groups blocks := by
  constructor
  · intro h
    obtain ⟨groups, blocks, hGDD⟩ := (existsGDD_iff_exists_fin k groupSizes).mp h
    let e : Fin groupSizes.sum ≃ ULift.{u} (Fin groupSizes.sum) := Equiv.ulift.symm
    exact ⟨ULift.{u} (Fin groupSizes.sum), inferInstance, _, _,
      (e.isGDDOfType_map_iff).mpr hGDD⟩
  · rintro ⟨V, hFV, groups, blocks, hGDD⟩
    exact ExistsGDD.of_isGDDOfType hGDD

end ExistsTransport

section Bridges

variable {V : Type*}

/-- A `k`-GDD of type `1^v` is a `(v, k, 1)`-BIBD. -/
theorem IsGDDOfType.isBIBD_of_replicate_one [Fintype V] {v k : ℕ}
    {groups blocks : Finset (Finset V)} (h : IsGDDOfType k (Multiset.replicate v 1) groups blocks) :
    blocks.IsBIBD v k 1 :=
  h.toIsUniformSetGDD.isBIBD_of_replicate_one h.2

/-- A `3`-GDD of type `1^v` is a Steiner triple system. -/
theorem IsGDDOfType.isSteinerTriple_of_replicate_one [Finite V] {v : ℕ}
    {groups blocks : Finset (Finset V)}
    (h : IsGDDOfType 3 (Multiset.replicate v 1) groups blocks) :
    IsSteinerTriple blocks :=
  h.toIsUniformSetGDD.isSteinerTriple_of_replicate_one h.2

/-- Every `(v, k, 1)`-BIBD with `2 ≤ k ≤ v` forms a `k`-GDD of type `1^v` via singleton groups. -/
theorem isGDDOfType_replicate_one_of_isBIBD [Fintype V] [DecidableEq V] {v k : ℕ}
    {blocks : Finset (Finset V)} (hB : blocks.IsBIBD v k 1) (hkv : k ≤ v) (hk : 2 ≤ k) :
    IsGDDOfType k (Multiset.replicate v 1) (Finset.univ.image singleton) blocks :=
  ⟨(isPairwiseGDD_iff_isUniformSetGDD _ _ _).mpr
      ⟨isUniformSetGDD_replicate_one_of_isBIBD hB, hB.nonempty (by omega : 2 ≤ v)⟩,
    hB.card_ground ▸ groupType_image_singleton⟩

/-- A uniform `k`-GDD of type `n^m` (`1 ≤ m`, `2 ≤ n`, `2 ≤ k`) induces a uniform matrix
`BlockDesign.IsGroupDivisibleDesign` with parameters `((m - 1) * n / (k - 1), k; 0, 1; m, n)`. -/
theorem IsUniformSetGDD.toMatrixGDD [Fintype V] [DecidableEq V] {m n k : ℕ}
    {groups blocks : Finset (Finset V)}
    (h : IsUniformSetGDD k groups blocks) (ht : groupType groups = Multiset.replicate m n)
    (hm : 1 ≤ m) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    let groupOf : V → groups := fun x ↦
      ⟨Classical.choose (h.1.1.2.2 x), (Classical.choose_spec (h.1.1.2.2 x)).1⟩
    let B : Matrix V blocks ℝ := Matrix.of fun x b ↦ if x ∈ b.val then 1 else 0
    IsGroupDivisibleDesign groupOf B ((m - 1) * n / (k - 1)) k 0 1 m n := by
  intro groupOf B
  have hcard_H : ∀ H ∈ groups, #H = n := fun H hH ↦ by
    have hmem : #H ∈ groupType groups := Multiset.mem_map.mpr ⟨H, hH, rfl⟩
    rw [ht] at hmem; exact Multiset.eq_of_mem_replicate hmem
  have hcard_groups : Fintype.card groups = m := by
    have hlen : (groupType groups).card = m := by rw [ht, Multiset.card_replicate]
    simpa [card_groupType] using hlen
  have hV : Fintype.card V = m * n := by
    rw [← h.1.1.sum_groupType_eq_card, ht, Multiset.sum_replicate, smul_eq_mul]
  have hgroupOf_mem : ∀ x : V, x ∈ (groupOf x).val := fun x ↦
    (Classical.choose_spec (h.1.1.2.2 x)).2
  have hgroupOf_eq : ∀ x : V, ∀ H ∈ groups, x ∈ H → (groupOf x).val = H := fun x H hH hx ↦
    h.1.1.eq_of_mem (groupOf x).property hH (hgroupOf_mem x) hx
  have hsame : ∀ x y : V, sameGroup groups x y ↔ groupOf x = groupOf y := fun x y ↦ by
    constructor
    · rintro ⟨H, hH, hx, hy⟩
      exact Subtype.ext ((hgroupOf_eq x H hH hx).trans (hgroupOf_eq y H hH hy).symm)
    · intro hxy; exact ⟨(groupOf x).val, (groupOf x).property, hgroupOf_mem x, hxy ▸ hgroupOf_mem y⟩
  have hk1 : 0 < k - 1 := by omega
  have hrow_eq : ∀ x : V, #(blocks.filter (x ∈ ·)) = (m - 1) * n / (k - 1) := fun x ↦ by
    have hmul := h.card_filter_mem_mul_eq (groupOf x).property (hgroupOf_mem x)
    rw [hV, hcard_H _ (groupOf x).property] at hmul
    have hmn_sub : m * n - n = (m - 1) * n := by
      calc m * n - n = (1 + (m - 1)) * n - n := by rw [Nat.add_sub_of_le hm]
        _ = (m - 1) * n := by ring_nf; omega
    rw [hmn_sub] at hmul; rw [← hmul, Nat.mul_div_cancel _ hk1]
  refine ⟨?_, hcard_groups, hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro x b; by_cases hxb : x ∈ b.val <;> simp [B, hxb]
  · intro H
    have hfilt : (Finset.univ.filter fun x : V ↦ groupOf x = H) = H.val := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hgx ↦ hgx ▸ hgroupOf_mem x, fun hx ↦ Subtype.ext
          (hgroupOf_eq x H.val H.property hx)⟩
    rw [hfilt, hcard_H H.val H.property]
  · intro x
    have hsum : ∑ b : blocks, B x b = (#(blocks.filter (x ∈ ·)) : ℝ) := by
      have h1 : ∑ b : blocks, B x b = ∑ b : blocks, if x ∈ b.val then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun b _ ↦ by by_cases hxb : x ∈ b.val <;> simp [B, hxb]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
      refine Finset.card_bij (fun b _ ↦ b.val) ?_ ?_ ?_
      · intro b hb; rw [mem_filter] at hb ⊢; exact ⟨b.property, hb.2⟩
      · intro b₁ _ b₂ _ heq; exact Subtype.ext heq
      · intro b hb; rw [mem_filter] at hb; exact ⟨⟨b, hb.1⟩, mem_filter.mpr ⟨mem_univ _, hb.2⟩, rfl⟩
    rw [hsum, hrow_eq x]
  · intro b
    have hsum : ∑ x : V, B x b = (#b.val : ℝ) := by
      have h1 : ∑ x : V, B x b = ∑ x : V, if x ∈ b.val then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hxb : x ∈ b.val <;> simp [B, hxb]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext x; simp
    rw [hsum, h.2 b.val b.property]
  · intro x y hxy hg
    rw [Matrix.mul_apply, Nat.cast_zero]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Matrix.transpose_apply]
    by_cases hx : x ∈ b.val
    · have hy : y ∉ b.val :=
        fun hy ↦ h.1.no_sameGroup_pair ((hsame x y).mpr hg) hxy b.val b.property ⟨hx, hy⟩
      simp [B, hx, hy]
    · simp [B, hx]
  · intro x y hg
    have hnsg : ¬ sameGroup groups x y := fun hsg ↦ hg ((hsame x y).mp hsg)
    obtain ⟨B₀, ⟨hB₀, hx₀, hy₀⟩, huniq⟩ := h.1.existsUnique_block hnsg
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨B₀, hB₀⟩]
    · simp [B, hx₀, hy₀]
    · intro b _ hbne
      rw [Matrix.transpose_apply]
      by_cases hx : x ∈ b.val
      · by_cases hy : y ∈ b.val
        · exact False.elim (hbne (Subtype.ext (huniq b.val ⟨b.property, hx, hy⟩)))
        · simp [B, hx, hy]
      · simp [B, hx]
    · intro habs; exact False.elim (habs (mem_univ _))

/-- A uniform `k`-GDD of type `n^m` (`1 ≤ m`, `2 ≤ n`, `2 ≤ k`) induces a uniform matrix
`BlockDesign.IsGroupDivisibleDesign` with parameters `((m - 1) * n / (k - 1), k; 0, 1; m, n)`. -/
theorem IsGDDOfType.toMatrixGDD [Fintype V] [DecidableEq V] {m n k : ℕ}
    {groups blocks : Finset (Finset V)}
    (h : IsGDDOfType k (Multiset.replicate m n) groups blocks)
    (hm : 1 ≤ m) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    let groupOf : V → groups := fun x ↦
      ⟨Classical.choose (h.1.partition.2.2 x), (Classical.choose_spec (h.1.partition.2.2 x)).1⟩
    let B : Matrix V blocks ℝ := Matrix.of fun x b ↦ if x ∈ b.val then 1 else 0
    IsGroupDivisibleDesign groupOf B ((m - 1) * n / (k - 1)) k 0 1 m n :=
  h.toIsUniformSetGDD.toMatrixGDD h.2 hm hn hk

/-- Converse matrix-to-set bridge: any matrix `BlockDesign.IsGroupDivisibleDesign` with
parameters `(r, k; 0, 1; m, n)` induces a uniform `k`-GDD `BlockDesign.IsUniformSetGDD` of type
`n^m` on the fiber partition `fibersFinset g` and column support blocks. -/
theorem IsGroupDivisibleDesign.toIsUniformSetGDD {ι b : Type*}
    [Fintype V] [Fintype ι] [Fintype b] [DecidableEq V] [DecidableEq ι]
    {g : V → ι} {B : Matrix V b ℝ} {r k m n : ℕ}
    (h : IsGroupDivisibleDesign g B r k 0 1 m n) :
    IsUniformSetGDD k (fibersFinset g)
        (Finset.univ.image fun j : b ↦ Finset.univ.filter fun x : V ↦ B x j = 1) ∧
      groupType (fibersFinset g) = Multiset.replicate m n := by
  have hsurj : Function.Surjective g := fun i ↦ by
    have hpos : 0 < #(Finset.univ.filter fun x : V ↦ g x = i) := by
      rw [h.card_fiber i]; have := h.two_le_n; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, (mem_filter.mp hx).2⟩
  have hpart : IsParallelClass (fibersFinset g) := isParallelClass_fibersFinset hsurj
  have htype : groupType (fibersFinset g) = Multiset.replicate m n := by
    rw [groupType_fibersFinset hsurj]
    have hconst : (Finset.univ : Finset ι).val.map
        (fun i : ι ↦ #(Finset.univ.filter fun x : V ↦ g x = i)) =
        (Finset.univ : Finset ι).val.map (fun _ ↦ n) :=
      Multiset.map_congr rfl fun i _ ↦ h.card_fiber i
    rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_univ, h.card_groups]
  refine ⟨?_, htype⟩
  rw [isUniformSetGDD_iff_sameGroup]
  have hterm_nonneg : ∀ (x y : V) (j : b), 0 ≤ B x j * B y j := fun x y j ↦ by
    rcases h.isZeroOne x j with h0 | h1 <;> rcases h.isZeroOne y j with h0' | h1' <;> simp [*]
  have hterm_eq : ∀ (x y : V) (j : b),
      B x j * B y j = if B x j = 1 ∧ B y j = 1 then (1 : ℝ) else 0 := fun x y j ↦ by
    rcases h.isZeroOne x j with h0 | h1 <;> rcases h.isZeroOne y j with h0' | h1' <;> simp [*]
  refine ⟨hpart, ?_, ?_, ?_⟩
  · intro A hA
    rcases mem_image.mp hA with ⟨j, _, rfl⟩
    have hsum : (∑ x : V, B x j) = (#(Finset.univ.filter fun x : V ↦ B x j = 1) : ℝ) := by
      have h1 : ∀ x : V, B x j = if B x j = 1 then (1 : ℝ) else 0 := fun x ↦ by
        rcases h.isZeroOne x j with h0 | h1 <;> simp [*]
      rw [Finset.sum_congr rfl fun x _ ↦ h1 x, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [h.col_sum j] at hsum
    exact (Nat.cast_injective hsum).symm
  · intro x y hsg hxy A hA ⟨hxA, hyA⟩
    rcases mem_image.mp hA with ⟨j, _, rfl⟩
    have hgx : g x = g y := (sameGroup_fibersFinset_iff x y).mp hsg
    have hBx : B x j = 1 := (mem_filter.mp hxA).2
    have hBy : B y j = 1 := (mem_filter.mp hyA).2
    have hge : (1 : ℝ) ≤ (B * B.transpose) x y := by
      rw [Matrix.mul_apply]
      calc (1 : ℝ) = B x j * B y j := by rw [hBx, hBy, mul_one]
        _ = B x j * B.transpose j y := by rw [Matrix.transpose_apply]
        _ ≤ ∑ j' : b, B x j' * B.transpose j' y :=
          Finset.single_le_sum (f := fun j' ↦ B x j' * B.transpose j' y)
            (fun j' _ ↦ by rw [Matrix.transpose_apply]; exact hterm_nonneg x y j') (mem_univ j)
    have hzero := h.same_group_pair x y hxy hgx
    rw [hzero, Nat.cast_zero] at hge
    linarith
  · intro x y hnsg
    have hgx : g x ≠ g y := fun hxy ↦ hnsg ((sameGroup_fibersFinset_iff x y).mpr hxy)
    have hdiff : ∑ j : b, B x j * B y j = (1 : ℝ) := by
      have hd := h.diff_group_pair x y hgx
      rw [Matrix.mul_apply] at hd
      simpa [Matrix.transpose_apply, Nat.cast_one] using hd
    have hex : ∃ j₀ : b, B x j₀ = 1 ∧ B y j₀ = 1 := by
      by_contra hnone
      simp only [not_exists, not_and] at hnone
      have hzero : ∑ j : b, B x j * B y j = (0 : ℝ) :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [hterm_eq]; split_ifs with hboth
          · exact False.elim (hnone j hboth.1 hboth.2)
          · rfl
      rw [hzero] at hdiff; exact zero_ne_one hdiff
    obtain ⟨j₀, hx₀, hy₀⟩ := hex
    refine ⟨Finset.univ.filter (fun z : V ↦ B z j₀ = 1),
      ⟨mem_image_of_mem _ (mem_univ j₀), mem_filter.mpr ⟨mem_univ x, hx₀⟩,
        mem_filter.mpr ⟨mem_univ y, hy₀⟩⟩, ?_⟩
    rintro A ⟨hA, hxA, hyA⟩
    rcases mem_image.mp hA with ⟨j, _, rfl⟩
    have hBx : B x j = 1 := (mem_filter.mp hxA).2
    have hBy : B y j = 1 := (mem_filter.mp hyA).2
    have hjeq : j = j₀ := by
      classical
      by_contra hjne
      have h2le : (2 : ℝ) ≤ ∑ j' : b, B x j' * B y j' := by
        calc (2 : ℝ) = B x j * B y j + B x j₀ * B y j₀ := by rw [hBx, hBy, hx₀, hy₀]; ring
          _ = ∑ j' ∈ ({j, j₀} : Finset b), B x j' * B y j' := by
            rw [Finset.sum_pair hjne]
          _ ≤ ∑ j' : b, B x j' * B y j' :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
              fun j' _ _ ↦ hterm_nonneg x y j'
      linarith
    subst hjeq; rfl

/-- Converse matrix-to-GDD bridge with nonempty block index type `b`. -/
theorem IsGroupDivisibleDesign.toIsGDDOfType {ι b : Type*}
    [Fintype V] [Fintype ι] [Fintype b] [DecidableEq V] [DecidableEq ι] [Nonempty b]
    {g : V → ι} {B : Matrix V b ℝ} {r k m n : ℕ}
    (h : IsGroupDivisibleDesign g B r k 0 1 m n) :
    IsGDDOfType k (Multiset.replicate m n) (fibersFinset g)
      (Finset.univ.image fun j : b ↦ Finset.univ.filter fun x : V ↦ B x j = 1) :=
  ⟨(isPairwiseGDD_iff_isUniformSetGDD _ _ _).mpr
      ⟨h.toIsUniformSetGDD.1, Finset.univ_nonempty.image _⟩,
    h.toIsUniformSetGDD.2⟩

end Bridges

section CountingAndCharacterizations

variable {V : Type*}

/-- Twice the number of cross-group pairs of a partition equals `|V|^2 - ∑ H ∈ groups, |H|^2`. -/
lemma IsGroupPartition.two_mul_card_crossGroupPairs [Fintype V] [DecidableEq V]
    {groups : Finset (Finset V)} (hp : IsGroupPartition groups) :
    2 * #(crossGroupPairs groups) = (Fintype.card V) ^ 2 - ∑ H ∈ groups, (#H) ^ 2 :=
  IsParallelClass.two_mul_card_crossGroupPairs hp

/-- Point degree identity: a point `x` in group `H` lies in `(|V| - |H|) / (k - 1)` blocks. -/
theorem IsPairwiseGDD.card_filter_mem_mul_eq [Fintype V] [DecidableEq V] {k : ℕ}
    {groups blocks : Finset (Finset V)} (h : IsPairwiseGDD k groups blocks)
    {H : Finset V} (hH : H ∈ groups) {x : V} (hx : x ∈ H) :
    #(blocks.filter (x ∈ ·)) * (k - 1) = Fintype.card V - #H :=
  h.toIsUniformSetGDD.card_filter_mem_mul_eq hH hx

/-- Total block-pair identity: `#blocks * k.choose 2 = #(crossGroupPairs groups)`. -/
theorem IsPairwiseGDD.card_blocks_mul_choose_two [Fintype V] [DecidableEq V] {k : ℕ}
    {groups blocks : Finset (Finset V)} (h : IsPairwiseGDD k groups blocks) :
    #blocks * k.choose 2 = #(crossGroupPairs groups) :=
  h.toIsUniformSetGDD.card_blocks_mul_choose_two

/-- Squared group-size block-pair identity: `2 * (#blocks * k.choose 2) = |V|^2 - ∑ H, |H|^2`. -/
theorem IsPairwiseGDD.two_mul_card_blocks_mul_choose_two [Fintype V] {k : ℕ}
    {groups blocks : Finset (Finset V)} (h : IsPairwiseGDD k groups blocks) :
    2 * (#blocks * k.choose 2) = (Fintype.card V) ^ 2 - ∑ H ∈ groups, (#H) ^ 2 :=
  h.toIsUniformSetGDD.two_mul_card_blocks_mul_choose_two

/-- Disjoint-pair pigeonhole characterization of `BlockDesign.IsPairwiseGDD`: a nonempty family of
`k`-blocks (`k ≥ 2`) with no same-group pair, pairwise intersections of size at most `1`, and total
pair count `#blocks * k.choose 2 = #(crossGroupPairs groups)` is a pairwise `k`-GDD. -/
theorem isPairwiseGDD_of_card_eq [Fintype V] [DecidableEq V] {k : ℕ}
    {groups blocks : Finset (Finset V)}
    (hpart : IsGroupPartition groups) (hne : blocks.Nonempty) (hk : ∀ B ∈ blocks, #B = k)
    (hno : ∀ B ∈ blocks, ∀ x ∈ B, ∀ y ∈ B, sameGroup groups x y → x = y)
    (hinter : ∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ → #(B₁ ∩ B₂) ≤ 1)
    (hcount : #blocks * k.choose 2 = #(crossGroupPairs groups)) :
    IsPairwiseGDD k groups blocks :=
  (isPairwiseGDD_iff_isUniformSetGDD _ _ _).mpr
    ⟨isUniformSetGDD_of_card_eq hpart hk hno hinter hcount, hne⟩

/-- Indexed-block characterization of `BlockDesign.IsPairwiseGDD`: when `mkBlock : ι → Finset V`
produces `k`-blocks (`k ≥ 2`) with no same-group pair, the map `(i, e) ↦ e` on pairs inside
`mkBlock i` is injective, and `Fintype.card ι * k.choose 2 = #(crossGroupPairs groups)`,
`Finset.univ.image mkBlock` is a pairwise `k`-GDD with `Fintype.card ι` distinct blocks. -/
theorem isPairwiseGDD_of_pairMap_inj [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]
    [Nonempty ι] {k : ℕ} {groups : Finset (Finset V)} (mkBlock : ι → Finset V)
    (hk2 : 2 ≤ k) (hpart : IsGroupPartition groups) (hcard : ∀ i : ι, #(mkBlock i) = k)
    (hno : ∀ i : ι, ∀ x ∈ mkBlock i, ∀ y ∈ mkBlock i, sameGroup groups x y → x = y)
    (hinj : ∀ i₁ i₂ : ι, ∀ e₁ ∈ (mkBlock i₁).powersetCard 2,
      ∀ e₂ ∈ (mkBlock i₂).powersetCard 2, e₁ = e₂ → i₁ = i₂)
    (hcount : Fintype.card ι * k.choose 2 = #(crossGroupPairs groups)) :
    IsPairwiseGDD k groups (Finset.univ.image mkBlock) :=
  (isPairwiseGDD_iff_isUniformSetGDD _ _ _).mpr
    ⟨isUniformSetGDD_of_pairMap_inj mkBlock hk2 hpart hcard hno hinj hcount,
      Finset.univ_nonempty.image mkBlock⟩

end CountingAndCharacterizations

section Witnesses

/-- Group partition of `Fin 6` into three pairs `{0, 1}`, `{2, 3}`, `{4, 5}` (type $2^3$). -/
@[expose] def threeGDDTwoThreeGroups : Finset (Finset (Fin 6)) :=
  {{0, 1}, {2, 3}, {4, 5}}

/-- The four triples forming a $3$-GDD of type $2^3$ on `Fin 6`. -/
@[expose] def threeGDDTwoThreeBlocks : Finset (Finset (Fin 6)) :=
  {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}}

lemma threeGDDTwoThreeGroups_def :
    threeGDDTwoThreeGroups = {{0, 1}, {2, 3}, {4, 5}} := rfl

lemma threeGDDTwoThreeBlocks_def :
    threeGDDTwoThreeBlocks = {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}} := rfl

/-- The explicit $4$-block family on `Fin 6` forms a $3$-GDD of type $2^3$. -/
lemma isGDDOfType_threeGDDTwoThree :
    IsGDDOfType 3 (gddType [(2, 3)]) threeGDDTwoThreeGroups threeGDDTwoThreeBlocks := by
  have hpart : IsGroupPartition threeGDDTwoThreeGroups := by
    rw [isGroupPartition_iff]
    refine ⟨by decide, fun x ↦ ?_⟩
    fin_cases x
    · exact ⟨{0, 1}, by decide, by decide⟩
    · exact ⟨{0, 1}, by decide, by decide⟩
    · exact ⟨{2, 3}, by decide, by decide⟩
    · exact ⟨{2, 3}, by decide, by decide⟩
    · exact ⟨{4, 5}, by decide, by decide⟩
    · exact ⟨{4, 5}, by decide, by decide⟩
  have hno : ∀ B ∈ threeGDDTwoThreeBlocks, ∀ x ∈ B, ∀ y ∈ B,
      sameGroup threeGDDTwoThreeGroups x y → x = y := by
    intro B hB x hx y hy hsg
    rcases hsg with ⟨H, hH, hxH, hyH⟩
    revert B hB H hH x hx hxH y hy hyH
    decide
  have hinter : ∀ B₁ ∈ threeGDDTwoThreeBlocks, ∀ B₂ ∈ threeGDDTwoThreeBlocks,
      B₁ ≠ B₂ → #(B₁ ∩ B₂) ≤ 1 := by decide
  have hcount : #threeGDDTwoThreeBlocks * Nat.choose 3 2 =
      #(crossGroupPairs threeGDDTwoThreeGroups) := by decide
  refine ⟨isPairwiseGDD_of_card_eq hpart (by decide) (by decide) hno hinter hcount, ?_⟩
  decide

/-- An empty block collection is never a pairwise `k`-GDD. -/
lemma not_isPairwiseGDD_empty {V : Type*} (k : ℕ) (groups : Finset (Finset V)) :
    ¬ IsPairwiseGDD k groups ∅ := fun h ↦
  not_nonempty_empty h.blocks_nonempty

/-- Positive `[Nontrivial]` non-vacuity witness for `BlockDesign.IsGDDOfType` on `Fin 6`. -/
theorem exists_nontrivial_isGDDOfType :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V)
      (groups blocks : Finset (Finset V)),
      IsGDDOfType 3 (gddType [(2, 3)]) groups blocks :=
  ⟨Fin 6, inferInstance, inferInstance, threeGDDTwoThreeGroups, threeGDDTwoThreeBlocks,
    isGDDOfType_threeGDDTwoThree⟩

/-- Negative `[Nontrivial]` witness for `BlockDesign.IsPairwiseGDD` on `Fin 6`. -/
theorem exists_nontrivial_not_isPairwiseGDD :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V)
      (groups blocks : Finset (Finset V)),
      IsGroupPartition groups ∧ ¬ IsPairwiseGDD 3 groups blocks :=
  ⟨Fin 6, inferInstance, inferInstance, threeGDDTwoThreeGroups, ∅,
    isGDDOfType_threeGDDTwoThree.1.partition, not_isPairwiseGDD_empty 3 _⟩

end Witnesses

end BlockDesign
