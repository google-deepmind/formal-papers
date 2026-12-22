module

public import PaperLib.Topology.CWComplex.Join
public import PaperLib.Topology.CWComplex.JoinSphere
public import PaperLib.Topology.CWComplex.SubcomplexLattice
public import Mathlib.Algebra.Order.Antidiag.Prod
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
public import TauCeti.Topology.Homotopy.Extension.Basic

import Mathlib.Topology.MetricSpace.Isometry
import TauCeti.Topology.CWComplex.Classical.Image
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.MetricSpace.Isometry.Basic

/-!
# Finite CW Structures, Subjoins, Subcomplex Distributivity, and Endpoint HEP for `TopJoin`

This module develops CW-complex subtype lifting, subjoin subspaces and homeomorphisms, the finite
CW-complex structure on `TopJoin X Y` for finite Hausdorff CW complexes `X` and `Y`, subcomplex
distributivity for `TopJoin.subjoinSubcomplex`, `TauCeti.FiniteCWType` closure under joins and
iterated suspensions, and the homotopy extension property for endpoint singletons.

## Main declarations

- `Topology.RelCWComplex.{nonempty_cell_zero, exists_mem_skeletonLT_one}`,
  `Topology.CWComplex.{univOfSubtype, finite_univOfSubtype}`.
- `TauCeti.HasHomotopyExtensionProperty.{of_homeomorph_singleton, nullhomotopic_of_contractible}`.
- `TopJoin.{subjoin, isClosed_subjoin, subjoinHomeomorph}`: subjoins and homeomorphism API.
- `TopJoin.{JoinCell, cwComplexUniv, finite_cwComplexUniv, subjoinSubcomplex,
  subjoinSubcomplexHomeomorph}`: finite CW structure on `TopJoin X Y` and subcomplex distributivity.
- `TauCeti.FiniteCWType.{topJoin, unreducedSuspension, joinPow, iterSuspension}`.
- `TopJoin.{hasHomotopyExtensionProperty_inl, hasHomotopyExtensionProperty_inr}`,
  `TopJoin.nontrivial_cwComplex_circle_join_witness`.

## References

* Kengo Okura, *On the Homotopy Type of the Polyhedral Join over the Independence Complex of a
  Forest*, arXiv:2303.11984 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex unitInterval
open scoped ContinuousMap

universe u v

/-! ### 1. CW Subtype Lifting, Zero-Cells, and HEP Helpers -/

namespace Topology

namespace RelCWComplex

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [RelCWComplex C ∅]

/-- Every nonempty absolute CW complex (in a Hausdorff ambient space) has at least one `0`-cell.
-/
@[alias_in CWComplex]
theorem nonempty_cell_zero (hC : C.Nonempty) : Nonempty (cell C 0) := by
  by_contra h0; rw [not_nonempty_iff] at h0
  have hskel : ∀ n : ℕ, (skeletonLT C (n : ℕ∞) : Set X) = ∅ := fun n ↦ by
    induction n with
    | zero => exact skeletonLT_zero_eq_base
    | succ m ih =>
      rw [Nat.cast_succ, ← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ, ih, empty_union]
      refine iUnion_eq_empty.2 fun j ↦ ?_; cases m with
      | zero => exact (h0.false j).elim
      | succ k =>
        have hne : (cellFrontier (C := C) (k + 1) j).Nonempty :=
          ⟨RelCWComplex.map (k + 1) j (Pi.single 0 1), Pi.single 0 1,
            by simp [mem_sphere_iff_norm, Pi.norm_single], rfl⟩
        exact absurd rfl (hne.mono ((cellFrontier_subset_skeletonLT (C := C) (k + 1) j).trans_eq
          (by simpa using ih))).ne_empty
  obtain ⟨x, hxC⟩ := hC; rw [← iUnion_skeletonLT_eq_complex (C := C), mem_iUnion] at hxC
  obtain ⟨n, hxn⟩ := hxC; rw [hskel n] at hxn; exact hxn

/-- Every nonempty absolute CW complex in a Hausdorff ambient space has a nonempty `0`-skeleton.
-/
@[alias_in CWComplex]
theorem exists_mem_skeletonLT_one (hC : C.Nonempty) : (skeletonLT C 1 : Set X).Nonempty := by
  obtain ⟨v⟩ := nonempty_cell_zero (C := C) hC
  exact ⟨RelCWComplex.map 0 v ![],
    openCell_subset_skeletonLT 0 v (by simp [openCell_zero_eq_singleton])⟩

end RelCWComplex

namespace CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

private def subtypeCellMap (n : ℕ) (i : cell C n) : PartialEquiv (Fin n → ℝ) C where
  toFun x := let _ := Classical.propDecidable
    if hx : RelCWComplex.map n i x ∈ C then ⟨RelCWComplex.map n i x, hx⟩
    else ⟨RelCWComplex.map n i 0, openCell_subset_complex n i (map_zero_mem_openCell n i)⟩
  invFun y := (RelCWComplex.map n i).symm (y : X)
  source := ball 0 1
  target := Subtype.val ⁻¹' (RelCWComplex.map n i).target
  map_source' x hx := by
    have := openCell_subset_complex n i ⟨x, hx, rfl⟩
    split_ifs; exact (RelCWComplex.map n i).map_source (by rwa [source_eq])
  map_target' _ hy := by simpa [source_eq] using (RelCWComplex.map n i).map_target hy
  left_inv' x hx := by
    have := openCell_subset_complex n i ⟨x, hx, rfl⟩
    split_ifs; exact (RelCWComplex.map n i).left_inv (by rwa [source_eq])
  right_inv' y hy := by
    have hmap := (RelCWComplex.map n i).right_inv hy
    apply Subtype.ext; split_ifs with h; exacts [hmap, (h (hmap.symm ▸ y.property)).elim]

omit [T2Space X] in
private lemma coe_subtypeCellMap_of_mem {n : ℕ} {i : cell C n} {x : Fin n → ℝ}
    (hx : x ∈ closedBall 0 1) : (subtypeCellMap C n i x : X) = RelCWComplex.map n i x := by
  have := closedCell_subset_complex n i ⟨x, hx, rfl⟩; dsimp only [subtypeCellMap]; split_ifs; rfl

omit [T2Space X] in
private lemma subtypeCellMap_image_of_subset {n : ℕ} {i : cell C n} {S : Set (Fin n → ℝ)}
    (hS : S ⊆ closedBall 0 1) :
    subtypeCellMap C n i '' S = Subtype.val ⁻¹' (RelCWComplex.map n i '' S) := by
  ext y; exact ⟨fun ⟨x, hxS, hxy⟩ ↦ ⟨x, hxS, hxy ▸ (coe_subtypeCellMap_of_mem C (hS hxS)).symm⟩,
    fun ⟨x, hxS, hxy⟩ ↦ ⟨x, hxS, Subtype.ext ((coe_subtypeCellMap_of_mem C (hS hxS)).trans hxy)⟩⟩

/-- Corestriction of a Hausdorff CW complex `C : Set X` to `(univ : Set C)` on the subtype `C`,
preserving the cell types `cell C n` and characteristic maps. -/
@[instance_reducible]
def univOfSubtype : CWComplex (univ : Set C) where
  cell := cell C
  map := subtypeCellMap C
  source_eq _ _ := rfl
  continuousOn n i := IsInducing.subtypeVal.continuousOn_iff.2
    ((continuousOn n i).congr fun _ hx ↦ coe_subtypeCellMap_of_mem C hx)
  continuousOn_symm n i :=
    (continuousOn_symm n i).comp continuous_subtypeVal.continuousOn fun _ hy ↦ hy
  pairwiseDisjoint' := fun ⟨n, i⟩ _ ⟨m, j⟩ _ hne ↦ by
    change Disjoint (subtypeCellMap C n i '' ball 0 1) (subtypeCellMap C m j '' ball 0 1)
    rw [subtypeCellMap_image_of_subset C ball_subset_closedBall,
      subtypeCellMap_image_of_subset C ball_subset_closedBall]
    exact (disjoint_openCell_of_ne (C := C) hne).preimage Subtype.val
  mapsTo' n i := by
    obtain ⟨J, hJ⟩ := mapsTo n i; refine ⟨J, fun x hx ↦ ?_⟩
    obtain ⟨m, hmn, j, hjJ, hxj⟩ := by simpa only [mem_iUnion, exists_prop] using hJ hx
    refine mem_iUnion₂.2 ⟨m, hmn, mem_iUnion₂.2 ⟨j, hjJ, ?_⟩⟩
    rw [subtypeCellMap_image_of_subset C Subset.rfl]
    change (subtypeCellMap C n i x : X) ∈ closedCell (C := C) m j
    rw [coe_subtypeCellMap_of_mem C (sphere_subset_closedBall hx)]; exact hxj
  closed' A _ hA := by
    have hce := (RelCWComplex.isClosed (C := C)).isClosedEmbedding_subtypeVal
    have hAcl : IsClosed (Subtype.val '' A) :=
      (CWComplex.closed C (Subtype.val '' A) (Subtype.coe_image_subset C A)).2 fun n j ↦ by
        rw [show (Subtype.val '' A) ∩ closedCell (C := C) n j =
          Subtype.val '' (A ∩ subtypeCellMap C n j '' closedBall 0 1) by
            rw [subtypeCellMap_image_of_subset C Subset.rfl, Set.image_inter_preimage, closedCell]]
        exact hce.isClosedMap _ (hA n j)
    rw [← preimage_image_eq A Subtype.coe_injective]; exact hAcl.preimage continuous_subtypeVal
  union' := eq_univ_of_forall fun y ↦ by
    obtain ⟨n, j, x, hx, hxy⟩ := by
      simpa only [← CWComplex.union (C := C), mem_iUnion] using y.property
    exact mem_iUnion₂.2 ⟨n, j, x, hx, Subtype.ext ((coe_subtypeCellMap_of_mem C hx).trans hxy)⟩

/-- Cell-type identification between `(univ : Set C)` (with `univOfSubtype C`) and `C`. -/
def univOfSubtypeCellEquiv (n : ℕ) :
    (let _ := univOfSubtype C; cell (univ : Set C) n) ≃ cell C n := Equiv.refl _

/-- Finiteness of `C` passes to the subtype CW structure `univOfSubtype C`. -/
theorem finite_univOfSubtype [hfin : RelCWComplex.Finite C] :
    let _ := univOfSubtype C; RelCWComplex.Finite (univ : Set C) :=
  let _ := univOfSubtype C
  { eventually_isEmpty_cell := hfin.eventually_isEmpty_cell, finite_cell := hfin.finite_cell }

theorem coe_map_univOfSubtype_apply (n : ℕ) (i : cell C n) {x : Fin n → ℝ}
    (hx : x ∈ closedBall 0 1) :
    ((let _ := univOfSubtype C; RelCWComplex.map (C := (univ : Set C)) n
      ((univOfSubtypeCellEquiv C n).symm i) x) : X) = RelCWComplex.map n i x :=
  coe_subtypeCellMap_of_mem C hx

@[simp]
theorem openCell_univOfSubtype (n : ℕ) (i : cell C n) :
    (let _ := univOfSubtype C; openCell (C := (univ : Set C)) n
      ((univOfSubtypeCellEquiv C n).symm i)) = Subtype.val ⁻¹' openCell (C := C) n i :=
  subtypeCellMap_image_of_subset C ball_subset_closedBall

@[simp]
theorem closedCell_univOfSubtype (n : ℕ) (i : cell C n) :
    (let _ := univOfSubtype C; closedCell (C := (univ : Set C)) n
      ((univOfSubtypeCellEquiv C n).symm i)) = Subtype.val ⁻¹' closedCell (C := C) n i :=
  subtypeCellMap_image_of_subset C Subset.rfl

@[simp]
theorem cellFrontier_univOfSubtype (n : ℕ) (i : cell C n) :
    (let _ := univOfSubtype C; cellFrontier (C := (univ : Set C)) n
      ((univOfSubtypeCellEquiv C n).symm i)) = Subtype.val ⁻¹' cellFrontier (C := C) n i :=
  subtypeCellMap_image_of_subset C sphere_subset_closedBall

end CWComplex

end Topology

namespace TauCeti.HasHomotopyExtensionProperty

/-- Transport the homotopy extension property of a closed singleton `{x₀}` across a
homeomorphism `e : X ≃ₜ Y`. -/
theorem of_homeomorph_singleton {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} (hx₀ : IsClosed ({x₀} : Set X))
    (h : HasHomotopyExtensionProperty ({x₀} : Set X)) (e : X ≃ₜ Y) :
    HasHomotopyExtensionProperty ({e x₀} : Set Y) := by
  simpa only [Set.image_singleton] using h.image_of_isClosed e hx₀

/-- Every continuous map out of a contractible space is nullhomotopic. -/
theorem nullhomotopic_of_contractible {A : Type u} {Y : Type v}
    [TopologicalSpace A] [TopologicalSpace Y] [ContractibleSpace A] (f : C(A, Y)) :
    f.Nullhomotopic := (id_nullhomotopic A).comp_right f

end TauCeti.HasHomotopyExtensionProperty

/-! ### 2. Subjoin Subsets and Homeomorphisms -/

namespace TopJoin

section Subjoin

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The **subjoin** `A * B ⊆ X * Y` of subsets `A : Set X` and `B : Set Y`, defined as the range
of `TopJoin.map` applied to the canonical subtype inclusions `A → X` and `B → Y`. -/
def subjoin (A : Set X) (B : Set Y) : Set (TopJoin X Y) :=
  range (map (ContinuousMap.subtypeVal A) (ContinuousMap.subtypeVal B))

theorem subjoin_def (A : Set X) (B : Set Y) :
    subjoin A B = range (map (ContinuousMap.subtypeVal A) (ContinuousMap.subtypeVal B)) := by rfl

/-- Explicit membership characterization of `TopJoin.subjoin A B`. -/
theorem mem_subjoin_iff {A : Set X} {B : Set Y} {z : TopJoin X Y} :
    z ∈ subjoin A B ↔ (∃ x ∈ A, z = inl x) ∨ (∃ y ∈ B, z = inr y) ∨
      (∃ t : I, ∃ x ∈ A, ∃ y ∈ B, z = seg t x y) := by
  constructor
  · rintro ⟨w, rfl⟩; induction w using ind with
    | hinl x => exact Or.inl ⟨x.val, x.property, by simp⟩
    | hinr y => exact Or.inr (Or.inl ⟨y.val, y.property, by simp⟩)
    | hseg t x y => exact Or.inr (Or.inr ⟨t, x.val, x.property, y.val, y.property, by simp⟩)
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨t, x, hx, y, hy, rfl⟩)
    exacts [⟨inl ⟨x, hx⟩, by simp⟩, ⟨inr ⟨y, hy⟩, by simp⟩, ⟨seg t ⟨x, hx⟩ ⟨y, hy⟩, by simp⟩]

@[simp, grind =]
theorem inl_mem_subjoin_iff {A : Set X} {B : Set Y} {x : X} : inl x ∈ subjoin A B ↔ x ∈ A := by
  rw [mem_subjoin_iff]; refine ⟨?_, fun hx ↦ Or.inl ⟨x, hx, rfl⟩⟩
  rintro (⟨x', hx', h⟩ | ⟨y', _, h⟩ | ⟨t, x', hx', _, _, h⟩)
  · exact (inl_injective h).symm ▸ hx'
  · exact (inl_ne_inr x y' h).elim
  · obtain rfl : t = 0 := by simpa using (congrArg height h).symm
    rw [seg_zero, inl_inj] at h; exact h ▸ hx'

@[simp, grind =]
theorem inr_mem_subjoin_iff {A : Set X} {B : Set Y} {y : Y} : inr y ∈ subjoin A B ↔ y ∈ B := by
  rw [mem_subjoin_iff]; refine ⟨?_, fun hy ↦ Or.inr (Or.inl ⟨y, hy, rfl⟩)⟩
  rintro (⟨x', _, h⟩ | ⟨y', hy', h⟩ | ⟨t, _, _, y', hy', h⟩)
  · exact (inl_ne_inr x' y h.symm).elim
  · exact (inr_injective h).symm ▸ hy'
  · obtain rfl : t = 1 := by simpa using (congrArg height h).symm
    rw [seg_one, inr_inj] at h; exact h ▸ hy'

theorem seg_mem_subjoin_iff_of_pos_of_lt_one {A : Set X} {B : Set Y} {t : I}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) {x : X} {y : Y} :
    seg t x y ∈ subjoin A B ↔ x ∈ A ∧ y ∈ B := by
  rw [mem_subjoin_iff]; refine ⟨?_, fun ⟨hx, hy⟩ ↦ Or.inr (Or.inr ⟨t, x, hx, y, hy, rfl⟩)⟩
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, hx', _, hy', h⟩)
  · exact (ht0.ne' (by simpa using congrArg (fun z : TopJoin X Y ↦ (height z : ℝ)) h)).elim
  · exact (ht1.ne (by simpa using congrArg (fun z : TopJoin X Y ↦ (height z : ℝ)) h)).elim
  · rcases Quotient.exact h with ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, rfl, rfl⟩
    exacts [(ht0.ne' (congrArg (fun u : I ↦ (u : ℝ)) h0)).elim,
      (ht1.ne (congrArg (fun u : I ↦ (u : ℝ)) h1)).elim, ⟨hx', hy'⟩]

theorem segMid_mem_subjoin_iff {A : Set X} {B : Set Y} (p : Ioo (0 : ℝ) 1 × X × Y) :
    segMid p ∈ subjoin A B ↔ p.2.1 ∈ A ∧ p.2.2 ∈ B := by
  rw [segMid_apply]; exact seg_mem_subjoin_iff_of_pos_of_lt_one p.1.property.1 p.1.property.2

theorem subjoin_empty_empty : subjoin (∅ : Set X) (∅ : Set Y) = ∅ := by
  ext z; simp [mem_subjoin_iff]

@[simp, grind =]
theorem subjoin_empty_right (A : Set X) : subjoin A (∅ : Set Y) = inl '' A := by
  ext z; simp [mem_subjoin_iff, eq_comm]

@[simp, grind =]
theorem subjoin_empty_left (B : Set Y) : subjoin (∅ : Set X) B = inr '' B := by
  ext z; simp [mem_subjoin_iff, eq_comm]

@[simp, grind =]
theorem subjoin_univ_univ : subjoin (univ : Set X) (univ : Set Y) = univ := by
  ext z; induction z using ind <;> simp [mem_subjoin_iff]

theorem subjoin_mono {A₁ A₂ : Set X} {B₁ B₂ : Set Y} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    subjoin A₁ B₁ ⊆ subjoin A₂ B₂ := by
  rintro z hz; rcases mem_subjoin_iff.1 hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨t, x, hx, y, hy, rfl⟩
  exacts [inl_mem_subjoin_iff.2 (hA hx), inr_mem_subjoin_iff.2 (hB hy),
    mem_subjoin_iff.2 (Or.inr (Or.inr ⟨t, x, hA hx, y, hB hy, rfl⟩))]

private lemma seg_Ioo_of_ne {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) : 0 < (t : ℝ) ∧ (t : ℝ) < 1 :=
  ⟨lt_of_le_of_ne t.property.1 fun h ↦ h0 (Subtype.ext h.symm),
   lt_of_le_of_ne t.property.2 fun h ↦ h1 (Subtype.ext h)⟩

private lemma seg_mem_subjoin_iff {A : Set X} {B : Set Y} (t : I) (x : X) (y : Y) :
    seg t x y ∈ subjoin A B ↔ (t = 0 ∧ x ∈ A) ∨ (t = 1 ∧ y ∈ B) ∨ (x ∈ A ∧ y ∈ B) := by
  by_cases h0 : t = 0; · subst h0; simp; tauto
  by_cases h1 : t = 1; · subst h1; simp
  obtain ⟨hp, hq⟩ := seg_Ioo_of_ne h0 h1
  simp [seg_mem_subjoin_iff_of_pos_of_lt_one hp hq, h0, h1]

@[simp, grind =]
theorem subjoin_union_left (A₁ A₂ : Set X) (B : Set Y) :
    subjoin (A₁ ∪ A₂) B = subjoin A₁ B ∪ subjoin A₂ B := by
  ext z; induction z using ind with
  | hinl => simp | hinr => simp
  | hseg t x y => simp only [mem_union, seg_mem_subjoin_iff]; tauto

@[simp, grind =]
theorem subjoin_union_right (A : Set X) (B₁ B₂ : Set Y) :
    subjoin A (B₁ ∪ B₂) = subjoin A B₁ ∪ subjoin A B₂ := by
  ext z; induction z using ind with
  | hinl => simp | hinr => simp
  | hseg t x y => simp only [mem_union, seg_mem_subjoin_iff]; tauto

@[simp, grind =]
theorem subjoin_inter (A₁ A₂ : Set X) (B₁ B₂ : Set Y) :
    subjoin (A₁ ∩ A₂) (B₁ ∩ B₂) = subjoin A₁ B₁ ∩ subjoin A₂ B₂ := by
  ext z; induction z using ind with
  | hinl => simp | hinr => simp
  | hseg t x y =>
    by_cases h0 : t = 0; · subst h0; simp
    by_cases h1 : t = 1; · subst h1; simp
    simp only [mem_inter_iff, seg_mem_subjoin_iff, h0, h1, false_and, false_or]; tauto

/-- If `A` and `B` are closed in `X` and `Y`, then the subjoin `subjoin A B` is closed in
`TopJoin X Y` (without requiring compactness or Hausdorff separation). -/
theorem isClosed_subjoin {A : Set X} {B : Set Y} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (subjoin A B) := by
  let q : Raw X Y → TopJoin X Y := Quotient.mk (setoid X Y)
  have hq : IsQuotientMap q := isQuotientMap_quot_mk; rw [← hq.isClosed_preimage]
  let M : Set (I × X × Y) :=
    ({(0 : I)} ×ˢ A ×ˢ univ) ∪ ({(1 : I)} ×ˢ univ ×ˢ B) ∪ (univ ×ˢ A ×ˢ B)
  have hpre : q ⁻¹' subjoin A B = Sum.inl '' A ∪ Sum.inr '' (Sum.inl '' B ∪ Sum.inr '' M) := by
    ext a; rcases a with x | y | ⟨t, x, y⟩
    · change inl x ∈ subjoin A B ↔ _; simp
    · change inr y ∈ subjoin A B ↔ _; simp
    · change seg t x y ∈ subjoin A B ↔ _
      simp only [mem_union, mem_image, Sum.inr.injEq, reduceCtorEq, exists_eq_right, and_false,
        exists_false, false_or]
      rw [seg_mem_subjoin_iff]
      simp only [M, mem_union, mem_prod, mem_singleton_iff, mem_univ, true_and, and_true]; tauto
  rw [hpre, isClosed_sum_iff]
  refine ⟨by simpa [preimage_image_eq _ Sum.inl_injective] using hA, ?_⟩
  have h1 : (Sum.inr : Y ⊕ I × X × Y → Raw X Y) ⁻¹' (Sum.inl '' A) = ∅ := by ext; simp
  have h2 : (Sum.inl : Y → Y ⊕ I × X × Y) ⁻¹' (Sum.inr '' M) = ∅ := by ext; simp
  have h3 : (Sum.inr : I × X × Y → Y ⊕ I × X × Y) ⁻¹' (Sum.inl '' B) = ∅ := by ext; simp
  simp only [preimage_union, preimage_image_eq _ Sum.inr_injective, h1, empty_union,
    isClosed_sum_iff, preimage_image_eq _ Sum.inl_injective, h2, union_empty, h3]
  exact ⟨hB, ((isClosed_singleton.prod (hA.prod isClosed_univ)).union
    (isClosed_singleton.prod (isClosed_univ.prod hB))).union (isClosed_univ.prod (hA.prod hB))⟩

/-- If `A` and `B` are compact and `X`, `Y` are Hausdorff, then `TopJoin.subjoin A B` is closed in
`TopJoin X Y`. -/
theorem isClosed_subjoin_of_compact [T2Space X] [T2Space Y] (A : Set X) (B : Set Y)
    [CompactSpace A] [CompactSpace B] : IsClosed (subjoin A B) :=
  (isClosedEmbedding_map (f := ContinuousMap.subtypeVal A) (g := ContinuousMap.subtypeVal B)
    Subtype.coe_injective Subtype.coe_injective).isClosed_range

/-- Canonical homeomorphism `TopJoin A B ≃ₜ TopJoin.subjoin A B` when `A` and `B` are compact
subspaces of Hausdorff spaces `X` and `Y`. -/
def subjoinHomeomorph [T2Space X] [T2Space Y] (A : Set X) (B : Set Y)
    [CompactSpace A] [CompactSpace B] : TopJoin A B ≃ₜ subjoin A B :=
  (isClosedEmbedding_map (f := ContinuousMap.subtypeVal A) (g := ContinuousMap.subtypeVal B)
    Subtype.coe_injective Subtype.coe_injective).isEmbedding.toHomeomorph

@[simp, grind =]
theorem coe_subjoinHomeomorph_apply [T2Space X] [T2Space Y] (A : Set X) (B : Set Y)
    [CompactSpace A] [CompactSpace B] (w : TopJoin A B) :
    (subjoinHomeomorph A B w : TopJoin X Y) =
      map (ContinuousMap.subtypeVal A) (ContinuousMap.subtypeVal B) w := by rfl

@[simp, grind =]
theorem subjoinHomeomorph_symm_inl [T2Space X] [T2Space Y] (A : Set X) (B : Set Y)
    [CompactSpace A] [CompactSpace B] (x : A) :
    (subjoinHomeomorph A B).symm ⟨inl (x : X), inl_mem_subjoin_iff.2 x.property⟩ = inl x := by
  apply (subjoinHomeomorph A B).injective; ext; simp

@[simp, grind =]
theorem subjoinHomeomorph_symm_inr [T2Space X] [T2Space Y] (A : Set X) (B : Set Y)
    [CompactSpace A] [CompactSpace B] (y : B) :
    (subjoinHomeomorph A B).symm ⟨inr (y : Y), inr_mem_subjoin_iff.2 y.property⟩ = inr y := by
  apply (subjoinHomeomorph A B).injective; ext; simp

@[simp, grind =]
theorem subjoinHomeomorph_symm_seg [T2Space X] [T2Space Y] (A : Set X) (B : Set Y)
    [CompactSpace A] [CompactSpace B] (t : I) (x : A) (y : B) :
    (subjoinHomeomorph A B).symm ⟨seg t (x : X) (y : Y),
      mem_subjoin_iff.2 (Or.inr (Or.inr ⟨t, x.val, x.property, y.val, y.property, rfl⟩))⟩ =
        seg t x y := by
  apply (subjoinHomeomorph A B).injective; ext; simp

end Subjoin

/-! ### 3. Finite CW Structure on `TopJoin X Y` and Subcomplex Distributivity -/

/-- Any topological join of finite CW complexes `(univ : Set X)` and `(univ : Set Y)` is compact.
-/
instance instCompactSpaceOfCW {X Y : Type u} [TopologicalSpace X] [hX : CWComplex (univ : Set X)]
    [hFinX : RelCWComplex.Finite (univ : Set X)] [TopologicalSpace Y]
    [hY : CWComplex (univ : Set Y)] [hFinY : RelCWComplex.Finite (univ : Set Y)] :
    CompactSpace (TopJoin X Y) :=
  have : CompactSpace X :=
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set X)))
  have : CompactSpace Y :=
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set Y)))
  TopJoin.compactSpace

section CellTypes
variable (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
  [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]

/-- Graded `n`-cell type for the CW complex `TopJoin X Y`. -/
@[expose]
def JoinCell : ℕ → Type u
  | 0 => cell (univ : Set X) 0 ⊕ cell (univ : Set Y) 0
  | k + 1 => cell (univ : Set X) (k + 1) ⊕ cell (univ : Set Y) (k + 1) ⊕
      (Σ pq : Finset.antidiagonal k, cell (univ : Set X) pq.val.1 × cell (univ : Set Y) pq.val.2)

variable {X Y}
/-- Left endpoint cell inclusion into `JoinCell X Y n`. -/
@[expose]
def JoinCell.inl : {n : ℕ} → cell (univ : Set X) n → JoinCell X Y n
  | 0, i => Sum.inl i | _ + 1, i => Sum.inl i

/-- Right endpoint cell inclusion into `JoinCell X Y n`. -/
@[expose]
def JoinCell.inr : {n : ℕ} → cell (univ : Set Y) n → JoinCell X Y n
  | 0, j => Sum.inr j | _ + 1, j => Sum.inr (Sum.inl j)

/-- Join cell constructor for `pq : Finset.antidiagonal k`, `p`-cell `i`, and `q`-cell `j`. -/
@[expose]
def JoinCell.join {k : ℕ} (pq : Finset.antidiagonal k)
    (i : cell (univ : Set X) pq.val.1) (j : cell (univ : Set Y) pq.val.2) : JoinCell X Y (k + 1) :=
  Sum.inr (Sum.inr ⟨pq, i, j⟩)

/-- Case-analysis principle for `JoinCell X Y n` into left cells, right cells, and join cells. -/
theorem JoinCell.ind {motive : ∀ {n : ℕ}, JoinCell X Y n → Prop}
    (hinl : ∀ {n : ℕ} (i : cell (univ : Set X) n), motive (JoinCell.inl i))
    (hinr : ∀ {n : ℕ} (j : cell (univ : Set Y) n), motive (JoinCell.inr j))
    (hjoin : ∀ {k : ℕ} (pq : Finset.antidiagonal k) (i : cell (univ : Set X) pq.val.1)
      (j : cell (univ : Set Y) pq.val.2), motive (JoinCell.join pq i j)) :
    ∀ {n : ℕ} (c : JoinCell X Y n), motive c := by
  intro n c; cases n with
  | zero => cases c with | inl i => exact hinl i | inr j => exact hinr j
  | succ k => cases c with
    | inl i => exact hinl i
    | inr c => cases c with | inl j => exact hinr j | inr p => exact hjoin p.1 p.2.1 p.2.2

end CellTypes

section CharacteristicMaps
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private def joinToI (r : ℝ) : I := Set.projIcc 0 1 zero_le_one ((r + 1) / 2)

private lemma joinToI_coe_of_mem {r : ℝ} (hr : r ∈ closedBall (0 : ℝ) 1) :
    (joinToI r : ℝ) = (r + 1) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.1 hr)
  rw [joinToI, Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma joinToI_Ioo_of_mem_ball {r : ℝ} (hr : r ∈ ball (0 : ℝ) 1) :
    0 < (joinToI r : ℝ) ∧ (joinToI r : ℝ) < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.1 hr)
  rw [joinToI_coe_of_mem (ball_subset_closedBall hr)]; exact ⟨by linarith, by linarith⟩

private lemma joinToI_neg_one : joinToI (-1) = 0 := by
  ext; rw [joinToI_coe_of_mem (by simp), Icc.coe_zero]; norm_num

private lemma joinToI_one : joinToI 1 = 1 := by
  ext; rw [joinToI_coe_of_mem (by simp), Icc.coe_one]; norm_num

private def joinOfI (t : I) : ℝ := 2 * (t : ℝ) - 1

private lemma joinOfI_mem_closedBall (t : I) : joinOfI t ∈ closedBall (0 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
  dsimp [joinOfI]; exact ⟨by linarith [t.property.1], by linarith [t.property.2]⟩

private lemma joinToI_joinOfI (t : I) : joinToI (joinOfI t) = t := by
  ext; rw [joinToI_coe_of_mem (joinOfI_mem_closedBall t)]; dsimp [joinOfI]; ring

private def joinIsometry {k : ℕ} (pq : Finset.antidiagonal k) :
    (Fin (k + 1) → ℝ) ≃ᵢ ((Fin pq.val.1 → ℝ) × (Fin pq.val.2 → ℝ)) × ℝ :=
  (Fin.initLastIsometry ℝ k).trans
    { toEquiv :=
        (Fin.appendIsometryOfEq (Finset.mem_antidiagonal.1 pq.property)).symm.toEquiv.prodCongr
          (Equiv.refl ℝ)
      isometry_toFun :=
        (Fin.appendIsometryOfEq (Finset.mem_antidiagonal.1 pq.property)).symm.isometry.prodMap
          isometry_id }

private lemma joinIsometry_zero {k : ℕ} (pq : Finset.antidiagonal k) :
    joinIsometry pq 0 = ((0, 0), 0) := by
  have h : (Fin.appendIsometryOfEq (Finset.mem_antidiagonal.1 pq.property)).symm (0 : Fin k → ℝ) =
      (0, 0) := by ext <;> simp
  change Prod.map (Fin.appendIsometryOfEq (Finset.mem_antidiagonal.1 pq.property)).symm id
    (Fin.initLastIsometry ℝ k 0) = ((0, 0), 0)
  rw [Fin.initLastIsometry_zero, Prod.map_apply, Prod.fst_zero, Prod.snd_zero, h]; rfl

private lemma joinIsometry_mem_closedBall_iff {k : ℕ} (pq : Finset.antidiagonal k)
    (x : Fin (k + 1) → ℝ) : x ∈ closedBall (0 : Fin (k + 1) → ℝ) 1 ↔
      (joinIsometry pq x).1.1 ∈ closedBall (0 : Fin pq.val.1 → ℝ) 1 ∧
      (joinIsometry pq x).1.2 ∈ closedBall (0 : Fin pq.val.2 → ℝ) 1 ∧
      (joinIsometry pq x).2 ∈ closedBall (0 : ℝ) 1 := by
  rw [mem_closedBall, ← IsometryEquiv.dist_eq (joinIsometry pq), joinIsometry_zero,
    ← mem_closedBall, ← closedBall_prod_same, ← closedBall_prod_same]
  simp only [mem_prod, and_assoc]

private lemma joinIsometry_mem_ball_iff {k : ℕ} (pq : Finset.antidiagonal k)
    (x : Fin (k + 1) → ℝ) : x ∈ ball (0 : Fin (k + 1) → ℝ) 1 ↔
      (joinIsometry pq x).1.1 ∈ ball (0 : Fin pq.val.1 → ℝ) 1 ∧
      (joinIsometry pq x).1.2 ∈ ball (0 : Fin pq.val.2 → ℝ) 1 ∧
      (joinIsometry pq x).2 ∈ ball (0 : ℝ) 1 := by
  rw [mem_ball, ← IsometryEquiv.dist_eq (joinIsometry pq), joinIsometry_zero,
    ← mem_ball, ← ball_prod_same, ← ball_prod_same]; simp only [mem_prod, and_assoc]

private lemma joinIsometry_mem_sphere_iff {k : ℕ} (pq : Finset.antidiagonal k)
    (x : Fin (k + 1) → ℝ) : x ∈ sphere (0 : Fin (k + 1) → ℝ) 1 ↔
      ((joinIsometry pq x).1.1 ∈ sphere (0 : Fin pq.val.1 → ℝ) 1 ∧
        (joinIsometry pq x).1.2 ∈ closedBall (0 : Fin pq.val.2 → ℝ) 1 ∧
        (joinIsometry pq x).2 ∈ closedBall (0 : ℝ) 1) ∨
      ((joinIsometry pq x).1.1 ∈ closedBall (0 : Fin pq.val.1 → ℝ) 1 ∧
        (joinIsometry pq x).1.2 ∈ sphere (0 : Fin pq.val.2 → ℝ) 1 ∧
        (joinIsometry pq x).2 ∈ closedBall (0 : ℝ) 1) ∨
      ((joinIsometry pq x).1.1 ∈ closedBall (0 : Fin pq.val.1 → ℝ) 1 ∧
        (joinIsometry pq x).1.2 ∈ closedBall (0 : Fin pq.val.2 → ℝ) 1 ∧
        (joinIsometry pq x).2 ∈ sphere (0 : ℝ) 1) := by
  rw [mem_sphere, ← IsometryEquiv.dist_eq (joinIsometry pq), joinIsometry_zero, ← mem_sphere,
    sphere_prod, sphere_prod, ← closedBall_prod_same]; simp only [mem_union, mem_prod]; tauto

private lemma disjoint_inl_segMid {S : Set X} {T : Set (Ioo (0 : ℝ) 1 × X × Y)} :
    Disjoint (inl '' S) (segMid '' T) := disjoint_left.2 fun _ ⟨_, _, h1⟩ ⟨p, _, h2⟩ ↦
  p.1.property.1.ne (congrArg Subtype.val (by simpa using congrArg height (h1.trans h2.symm)))

private lemma disjoint_inr_segMid {S : Set Y} {T : Set (Ioo (0 : ℝ) 1 × X × Y)} :
    Disjoint (inr '' S) (segMid '' T) := disjoint_left.2 fun _ ⟨_, _, h1⟩ ⟨p, _, h2⟩ ↦
  p.1.property.2.ne' (congrArg Subtype.val (by simpa using congrArg height (h1.trans h2.symm)))

private lemma segMid_symm_apply (p : Ioo (0 : ℝ) 1 × X × Y) :
    isOpenEmbedding_segMid.toHomeomorph.symm ⟨segMid p, p, rfl⟩ = p :=
  isOpenEmbedding_segMid.toHomeomorph.symm_apply_apply p

variable [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]

private def joinMidCellMap {k : ℕ} (pq : Finset.antidiagonal k)
    (i : cell (univ : Set X) pq.val.1) (j : cell (univ : Set Y) pq.val.2) :
    PartialEquiv (Fin (k + 1) → ℝ) (TopJoin X Y) where
  toFun x := let q := joinIsometry pq x
    seg (joinToI q.2) (RelCWComplex.map pq.val.1 i q.1.1) (RelCWComplex.map pq.val.2 j q.1.2)
  invFun z := let _ := Classical.propDecidable
    if hz : z ∈ range (segMid (X := X) (Y := Y)) then
      let w := isOpenEmbedding_segMid.toHomeomorph.symm ⟨z, hz⟩
      (joinIsometry pq).symm (((RelCWComplex.map pq.val.1 i).symm w.2.1,
        (RelCWComplex.map pq.val.2 j).symm w.2.2), 2 * (w.1 : ℝ) - 1)
    else 0
  source := ball 0 1
  target := segMid '' ((univ : Set (Ioo (0 : ℝ) 1)) ×ˢ
    openCell (C := (univ : Set X)) pq.val.1 i ×ˢ openCell (C := (univ : Set Y)) pq.val.2 j)
  map_source' x hx := by
    obtain ⟨hu, hv, hr⟩ := (joinIsometry_mem_ball_iff pq x).1 hx
    obtain ⟨hp, hq⟩ := joinToI_Ioo_of_mem_ball hr
    exact ⟨(⟨(joinToI (joinIsometry pq x).2 : ℝ), hp, hq⟩, RelCWComplex.map pq.val.1 i
      (joinIsometry pq x).1.1, RelCWComplex.map pq.val.2 j (joinIsometry pq x).1.2),
      ⟨mem_univ _, ⟨_, hu, rfl⟩, ⟨_, hv, rfl⟩⟩, by simp⟩
  map_target' z hz := by
    rcases hz with ⟨⟨t, a, b⟩, ⟨_, ha, hb⟩, rfl⟩
    dsimp only; rw [dite_eq_left ⟨_, rfl⟩, segMid_symm_apply, joinIsometry_mem_ball_iff,
      IsometryEquiv.apply_symm_apply, ← source_eq (C := (univ : Set X)) pq.val.1 i,
      ← source_eq (C := (univ : Set Y)) pq.val.2 j]
    exact ⟨(RelCWComplex.map pq.val.1 i).map_target (by simpa [openCell, source_eq] using ha),
      (RelCWComplex.map pq.val.2 j).map_target (by simpa [openCell, source_eq] using hb),
      by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [t.property.1], by
        linarith [t.property.2]⟩⟩
  left_inv' x hx := by
    obtain ⟨hu, hv, hr⟩ := (joinIsometry_mem_ball_iff pq x).1 hx
    obtain ⟨hp, hq⟩ := joinToI_Ioo_of_mem_ball hr
    let t : Ioo (0 : ℝ) 1 := ⟨(joinToI (joinIsometry pq x).2 : ℝ), hp, hq⟩
    let a := RelCWComplex.map pq.val.1 i (joinIsometry pq x).1.1
    let b := RelCWComplex.map pq.val.2 j (joinIsometry pq x).1.2
    have hseg : seg (joinToI (joinIsometry pq x).2) a b = segMid (t, a, b) := by simp [t]
    dsimp only; rw [hseg, dite_eq_left ⟨_, rfl⟩, segMid_symm_apply,
      (RelCWComplex.map pq.val.1 i).left_inv (by rwa [source_eq]),
      (RelCWComplex.map pq.val.2 j).left_inv (by rwa [source_eq]),
      show 2 * (t : ℝ) - 1 = (joinIsometry pq x).2 by
        change 2 * (joinToI (joinIsometry pq x).2 : ℝ) - 1 = _
        rw [joinToI_coe_of_mem (ball_subset_closedBall hr)]; ring]
    exact (joinIsometry pq).symm_apply_apply x
  right_inv' z hz := by
    rcases hz with ⟨⟨t, a, b⟩, ⟨_, ha, hb⟩, rfl⟩
    dsimp only; rw [dite_eq_left ⟨_, rfl⟩, segMid_symm_apply, IsometryEquiv.apply_symm_apply]
    dsimp only
    rw [(RelCWComplex.map pq.val.1 i).right_inv (by simpa [openCell, source_eq] using ha),
      (RelCWComplex.map pq.val.2 j).right_inv (by simpa [openCell, source_eq] using hb)]
    change seg (joinToI (joinOfI ⟨t.val, t.property.1.le, t.property.2.le⟩)) a b = _
    rw [joinToI_joinOfI]; simp

private lemma continuousOn_joinMidCellMap {k : ℕ} (pq : Finset.antidiagonal k)
    (i : cell (univ : Set X) pq.val.1) (j : cell (univ : Set Y) pq.val.2) :
    ContinuousOn (joinMidCellMap pq i j) (closedBall 0 1) := by
  have hm₁ := (continuousOn pq.val.1 i).comp (continuous_fst.comp (continuous_fst.comp
    (joinIsometry pq).continuous)).continuousOn fun x hx ↦ ((joinIsometry_mem_closedBall_iff pq x).1
      hx).1
  have hm₂ := (continuousOn pq.val.2 j).comp (continuous_snd.comp (continuous_fst.comp
    (joinIsometry pq).continuous)).continuousOn fun x hx ↦ ((joinIsometry_mem_closedBall_iff pq x).1
      hx).2.1
  have hI : Continuous (fun x ↦ joinToI (joinIsometry pq x).2) :=
    (continuous_projIcc.comp ((continuous_id.add continuous_const).div_const 2)).comp
      (continuous_snd.comp (joinIsometry pq).continuous)
  exact continuous_seg.comp_continuousOn (hI.continuousOn.prodMk (hm₁.prodMk hm₂))

private lemma continuousOn_symm_joinMidCellMap {k : ℕ} (pq : Finset.antidiagonal k)
    (i : cell (univ : Set X) pq.val.1) (j : cell (univ : Set Y) pq.val.2) :
    ContinuousOn (joinMidCellMap pq i j).symm (joinMidCellMap pq i j).target := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hsub : ∀ z : (joinMidCellMap pq i j).target,
      (z : TopJoin X Y) ∈ range (segMid (X := X) (Y := Y)) := fun ⟨_, p, _, rfl⟩ ↦ ⟨p, rfl⟩
  let g : (joinMidCellMap pq i j).target → Ioo (0 : ℝ) 1 × X × Y :=
    fun z ↦ isOpenEmbedding_segMid.toHomeomorph.symm ⟨z.val, hsub z⟩
  have hg : Continuous g := isOpenEmbedding_segMid.toHomeomorph.symm.continuous.comp
    (continuous_subtypeVal.subtype_mk hsub)
  have hg_mem : ∀ z : (joinMidCellMap pq i j).target,
      (g z).2.1 ∈ (RelCWComplex.map pq.val.1 i).target ∧
      (g z).2.2 ∈ (RelCWComplex.map pq.val.2 j).target := by
    rintro ⟨_, ⟨t, a, b⟩, ⟨_, ha, hb⟩, rfl⟩
    rw [show g ⟨segMid (t, a, b), ⟨_, ⟨mem_univ _, ha, hb⟩, rfl⟩⟩ = (t, a, b) from
      segMid_symm_apply (t, a, b)]
    exact ⟨by simpa [openCell, source_eq] using ha, by simpa [openCell, source_eq] using hb⟩
  have hga := (continuousOn_symm pq.val.1 i).comp_continuous (continuous_fst.comp
    (continuous_snd.comp hg)) fun z ↦ (hg_mem z).1
  have hgb := (continuousOn_symm pq.val.2 j).comp_continuous (continuous_snd.comp
    (continuous_snd.comp hg)) fun z ↦ (hg_mem z).2
  have hgt : Continuous (fun z : (joinMidCellMap pq i j).target ↦ 2 * ((g z).1 : ℝ) - 1) :=
    (continuous_const.mul (continuous_subtypeVal.comp (continuous_fst.comp hg))).sub
      continuous_const
  refine ((joinIsometry pq).symm.continuous.comp ((hga.prodMk hgb).prodMk hgt)).congr fun z ↦ ?_
  have hinv (w : TopJoin X Y) (hw : w ∈ range (segMid (X := X) (Y := Y))) :
      (joinMidCellMap pq i j).symm w = (joinIsometry pq).symm (((RelCWComplex.map pq.val.1 i).symm
        (isOpenEmbedding_segMid.toHomeomorph.symm ⟨w, hw⟩).2.1, (RelCWComplex.map pq.val.2 j).symm
        (isOpenEmbedding_segMid.toHomeomorph.symm ⟨w, hw⟩).2.2),
        2 * ((isOpenEmbedding_segMid.toHomeomorph.symm ⟨w, hw⟩).1 : ℝ) - 1) := by
    dsimp only [joinMidCellMap]; exact dite_eq_left hw
  exact (hinv z.val (hsub z)).symm

private lemma image_closedBall_joinMidCellMap {k : ℕ} (pq : Finset.antidiagonal k)
    (i : cell (univ : Set X) pq.val.1) (j : cell (univ : Set Y) pq.val.2) :
    joinMidCellMap pq i j '' closedBall 0 1 =
      subjoin (closedCell (C := (univ : Set X)) pq.val.1 i)
        (closedCell (C := (univ : Set Y)) pq.val.2 j) := by
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩; rw [joinIsometry_mem_closedBall_iff] at hx
    exact mem_subjoin_iff.2 (Or.inr (Or.inr ⟨joinToI (joinIsometry pq x).2,
      _, ⟨_, hx.1, rfl⟩, _, ⟨_, hx.2.1, rfl⟩, rfl⟩))
  · rintro hz; rcases mem_subjoin_iff.1 hz with ⟨a, ⟨u, hu, rfl⟩, rfl⟩ |
        ⟨b, ⟨v, hv, rfl⟩, rfl⟩ | ⟨t, a, ⟨u, hu, rfl⟩, b, ⟨v, hv, rfl⟩, rfl⟩
    · exact ⟨(joinIsometry pq).symm ((u, 0), -1), by
        rw [joinIsometry_mem_closedBall_iff, IsometryEquiv.apply_symm_apply]
        exact ⟨hu, mem_closedBall_self zero_le_one, by simp⟩,
        by dsimp [joinMidCellMap]; rw [IsometryEquiv.apply_symm_apply, joinToI_neg_one, seg_zero]⟩
    · exact ⟨(joinIsometry pq).symm ((0, v), 1), by
        rw [joinIsometry_mem_closedBall_iff, IsometryEquiv.apply_symm_apply]
        exact ⟨mem_closedBall_self zero_le_one, hv, by simp⟩,
        by dsimp [joinMidCellMap]; rw [IsometryEquiv.apply_symm_apply, joinToI_one, seg_one]⟩
    · exact ⟨(joinIsometry pq).symm ((u, v), joinOfI t), by
        rw [joinIsometry_mem_closedBall_iff, IsometryEquiv.apply_symm_apply]
        exact ⟨hu, hv, joinOfI_mem_closedBall t⟩,
        by dsimp [joinMidCellMap]; rw [IsometryEquiv.apply_symm_apply, joinToI_joinOfI]⟩

end CharacteristicMaps

@[instance_reducible]
private def inlRelCW (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] : RelCWComplex (range (@inl X Y)) ∅ :=
  (isClosedEmbedding_inl (X := X) (Y := Y)).relCWComplex (C := (univ : Set X)) (D := ∅)
    image_univ (image_empty _)

@[instance_reducible]
private def inrRelCW (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set Y)] : RelCWComplex (range (@inr X Y)) ∅ :=
  (isClosedEmbedding_inr (X := X) (Y := Y)).relCWComplex (C := (univ : Set Y)) (D := ∅)
    image_univ (image_empty _)

private def inlCellMap {X : Type u} (Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] (n : ℕ) (i : cell (univ : Set X) n) :
    PartialEquiv (Fin n → ℝ) (TopJoin X Y) :=
  let _ := inlRelCW X Y; RelCWComplex.map (C := range (@inl X Y)) (D := ∅) n
    (((isClosedEmbedding_inl (X := X) (Y := Y)).relCWComplexCellEquiv image_univ
      (image_empty _) n).symm i)

private def inrCellMap (X : Type u) {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set Y)] (n : ℕ) (j : cell (univ : Set Y) n) :
    PartialEquiv (Fin n → ℝ) (TopJoin X Y) :=
  let _ := inrRelCW X Y; RelCWComplex.map (C := range (@inr X Y)) (D := ∅) n
    (((isClosedEmbedding_inr (X := X) (Y := Y)).relCWComplexCellEquiv image_univ
      (image_empty _) n).symm j)

private lemma coe_inlCellMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] {n : ℕ} (i : cell (univ : Set X) n) :
    ⇑(inlCellMap Y n i) = inl ∘ RelCWComplex.map n i := by
  dsimp only [inlCellMap, inlRelCW]
  have h := (isClosedEmbedding_inl (X := X) (Y := Y)).coe_map_relCWComplex (C := (univ : Set X))
    (D := ∅) image_univ (image_empty _) n (((isClosedEmbedding_inl (X := X)
      (Y := Y)).relCWComplexCellEquiv image_univ (image_empty _) n).symm i)
  rwa [Equiv.apply_symm_apply] at h

private lemma coe_inrCellMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set Y)] {n : ℕ} (j : cell (univ : Set Y) n) :
    ⇑(inrCellMap X n j) = inr ∘ RelCWComplex.map n j := by
  dsimp only [inrCellMap, inrRelCW]
  have h := (isClosedEmbedding_inr (X := X) (Y := Y)).coe_map_relCWComplex (C := (univ : Set Y))
    (D := ∅) image_univ (image_empty _) n (((isClosedEmbedding_inr (X := X)
      (Y := Y)).relCWComplexCellEquiv image_univ (image_empty _) n).symm j)
  rwa [Equiv.apply_symm_apply] at h

section CWUniv

variable {X Y : Type u} [TopologicalSpace X] [hX : CWComplex (univ : Set X)]
  [TopologicalSpace Y] [hY : CWComplex (univ : Set Y)]

private def joinCellMap : (n : ℕ) → JoinCell X Y n → PartialEquiv (Fin n → ℝ) (TopJoin X Y)
  | 0, Sum.inl i => inlCellMap Y 0 i
  | 0, Sum.inr j => inrCellMap X 0 j
  | k + 1, Sum.inl i => inlCellMap Y (k + 1) i
  | k + 1, Sum.inr (Sum.inl j) => inrCellMap X (k + 1) j
  | _ + 1, Sum.inr (Sum.inr ⟨pq, i, j⟩) => joinMidCellMap pq i j

private lemma joinCellMap_inl (n : ℕ) (i : cell (univ : Set X) n) :
    joinCellMap n (JoinCell.inl i : JoinCell X Y n) = inlCellMap Y n i := by cases n <;> rfl

private lemma joinCellMap_inr (n : ℕ) (j : cell (univ : Set Y) n) :
    joinCellMap n (JoinCell.inr j : JoinCell X Y n) = inrCellMap X n j := by cases n <;> rfl

private lemma joinCellMap_image_ball_inl (n : ℕ) (i : cell (univ : Set X) n) :
    joinCellMap n (JoinCell.inl i : JoinCell X Y n) '' ball 0 1 =
      inl '' openCell (C := (univ : Set X)) n i := by
  rw [joinCellMap_inl, coe_inlCellMap, image_comp, openCell]

private lemma joinCellMap_image_ball_inr (n : ℕ) (j : cell (univ : Set Y) n) :
    joinCellMap n (JoinCell.inr j : JoinCell X Y n) '' ball 0 1 =
      inr '' openCell (C := (univ : Set Y)) n j := by
  rw [joinCellMap_inr, coe_inrCellMap, image_comp, openCell]

private lemma joinCellMap_image_closedBall_inl (n : ℕ) (i : cell (univ : Set X) n) :
    joinCellMap n (JoinCell.inl i : JoinCell X Y n) '' closedBall 0 1 =
      inl '' closedCell (C := (univ : Set X)) n i := by
  rw [joinCellMap_inl, coe_inlCellMap, image_comp, closedCell]

private lemma joinCellMap_image_closedBall_inr (n : ℕ) (j : cell (univ : Set Y) n) :
    joinCellMap n (JoinCell.inr j : JoinCell X Y n) '' closedBall 0 1 =
      inr '' closedCell (C := (univ : Set Y)) n j := by
  rw [joinCellMap_inr, coe_inrCellMap, image_comp, closedCell]

private lemma pairwiseDisjoint_joinCellMap :
    (univ : Set (Σ n, JoinCell X Y n)).PairwiseDisjoint
      (fun nc ↦ joinCellMap nc.1 nc.2 '' ball 0 1) := by
  rintro ⟨n, c₁⟩ - ⟨m, c₂⟩ - hne
  change Disjoint (joinCellMap n c₁ '' ball 0 1) (joinCellMap m c₂ '' ball 0 1)
  have hmid {k : ℕ} (pq : Finset.antidiagonal k) (i : cell (univ : Set X) pq.val.1)
      (j : cell (univ : Set Y) pq.val.2) :
      joinCellMap (k + 1) (JoinCell.join pq i j) '' ball 0 1 = (joinMidCellMap pq i j).target :=
    (joinMidCellMap pq i j).image_source_eq_target
  have hinlr {S : Set X} {T : Set Y} : Disjoint (inl '' S) (inr '' T) :=
    disjoint_left.2 fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ inl_ne_inr _ _ (h1.trans h2.symm)
  induction c₁ using JoinCell.ind with
  | hinl i₁ =>
    rw [joinCellMap_image_ball_inl]; induction c₂ using JoinCell.ind with
    | hinl i₂ =>
      rw [joinCellMap_image_ball_inl]
      exact (disjoint_image_iff inl_injective).2 (disjoint_openCell_of_ne fun heq ↦ hne <| by
        obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 heq; obtain rfl := eq_of_heq hi; rfl)
    | hinr j₂ => rw [joinCellMap_image_ball_inr]; exact hinlr
    | hjoin pq₂ i₂ j₂ => rw [hmid]; exact disjoint_inl_segMid
  | hinr j₁ =>
    rw [joinCellMap_image_ball_inr]; induction c₂ using JoinCell.ind with
    | hinl i₂ => rw [joinCellMap_image_ball_inl]; exact hinlr.symm
    | hinr j₂ =>
      rw [joinCellMap_image_ball_inr]
      exact (disjoint_image_iff inr_injective).2 (disjoint_openCell_of_ne fun heq ↦ hne <| by
        obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 heq; obtain rfl := eq_of_heq hj; rfl)
    | hjoin pq₂ i₂ j₂ => rw [hmid]; exact disjoint_inr_segMid
  | hjoin pq₁ i₁ j₁ =>
    rw [hmid]; induction c₂ using JoinCell.ind with
    | hinl i₂ => rw [joinCellMap_image_ball_inl]; exact disjoint_inl_segMid.symm
    | hinr j₂ => rw [joinCellMap_image_ball_inr]; exact disjoint_inr_segMid.symm
    | hjoin pq₂ i₂ j₂ =>
      rw [hmid]; refine disjoint_left.2 fun _ ⟨p₁, hp₁, h1⟩ ⟨p₂, hp₂, h2⟩ ↦ hne ?_
      obtain rfl : p₁ = p₂ := isOpenEmbedding_segMid.injective (h1.trans h2.symm)
      obtain ⟨hp_eq, hi_eq⟩ := Sigma.mk.inj_iff.1
        (eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨p₁.2.1, hp₁.2.1, hp₂.2.1⟩))
      obtain ⟨hq_eq, hj_eq⟩ := Sigma.mk.inj_iff.1
        (eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨p₁.2.2, hp₁.2.2, hp₂.2.2⟩))
      have hk_eq := (Finset.mem_antidiagonal.1 pq₁.property).symm.trans
        ((congrArg₂ (· + ·) hp_eq hq_eq).trans (Finset.mem_antidiagonal.1 pq₂.property))
      subst hk_eq; obtain rfl : pq₁ = pq₂ := Subtype.ext (Prod.ext hp_eq hq_eq)
      obtain rfl := eq_of_heq hi_eq; obtain rfl := eq_of_heq hj_eq; rfl

private lemma mapsTo_joinCellMap (n : ℕ) (c : JoinCell X Y n) :
    MapsTo (joinCellMap n c) (sphere 0 1)
      (⋃ (m < n) (c' : JoinCell X Y m), joinCellMap m c' '' closedBall 0 1) := by
  induction c using JoinCell.ind with
  | @hinl d i =>
    intro x hx
    obtain ⟨_, hJ⟩ := CWComplex.cellFrontier_subset_finite_closedCell (C := (univ : Set X)) d i
    obtain ⟨m, hm, i', _, hxi'⟩ := by simpa only [mem_iUnion, exists_prop] using hJ ⟨x, hx, rfl⟩
    refine mem_iUnion₂.2 ⟨m, hm, mem_iUnion.2 ⟨JoinCell.inl i', ?_⟩⟩
    rw [joinCellMap_image_closedBall_inl, joinCellMap_inl, coe_inlCellMap]; exact ⟨_, hxi', rfl⟩
  | @hinr d j =>
    intro x hx
    obtain ⟨_, hJ⟩ := CWComplex.cellFrontier_subset_finite_closedCell (C := (univ : Set Y)) d j
    obtain ⟨m, hm, j', _, hxj'⟩ := by simpa only [mem_iUnion, exists_prop] using hJ ⟨x, hx, rfl⟩
    refine mem_iUnion₂.2 ⟨m, hm, mem_iUnion.2 ⟨JoinCell.inr j', ?_⟩⟩
    rw [joinCellMap_image_closedBall_inr, joinCellMap_inr, coe_inrCellMap]; exact ⟨_, hxj', rfl⟩
  | @hjoin k pq i j =>
    intro x hx
    obtain ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩ | ⟨hu, hv, hr⟩ := (joinIsometry_mem_sphere_iff pq x).1 hx
    · obtain ⟨_, hJ⟩ :=
        CWComplex.cellFrontier_subset_finite_closedCell (C := (univ : Set X)) pq.val.1 i
      obtain ⟨p', hp', i', _, hxi'⟩ := by simpa only [mem_iUnion, exists_prop] using hJ ⟨_, hu, rfl⟩
      refine mem_iUnion₂.2 ⟨p' + pq.val.2 + 1,
        by have := Finset.mem_antidiagonal.1 pq.property; omega,
        mem_iUnion.2 ⟨JoinCell.join ⟨(p', pq.val.2), Finset.mem_antidiagonal.2 rfl⟩ i' j, ?_⟩⟩
      change _ ∈ joinMidCellMap _ _ _ '' closedBall 0 1; rw [image_closedBall_joinMidCellMap]
      exact mem_subjoin_iff.2 (Or.inr (Or.inr ⟨_, _, hxi', _, ⟨_, hv, rfl⟩, rfl⟩))
    · obtain ⟨_, hJ⟩ :=
        CWComplex.cellFrontier_subset_finite_closedCell (C := (univ : Set Y)) pq.val.2 j
      obtain ⟨q', hq', j', _, hxj'⟩ := by simpa only [mem_iUnion, exists_prop] using hJ ⟨_, hv, rfl⟩
      refine mem_iUnion₂.2 ⟨pq.val.1 + q' + 1,
        by have := Finset.mem_antidiagonal.1 pq.property; omega,
        mem_iUnion.2 ⟨JoinCell.join ⟨(pq.val.1, q'), Finset.mem_antidiagonal.2 rfl⟩ i j', ?_⟩⟩
      change _ ∈ joinMidCellMap _ _ _ '' closedBall 0 1; rw [image_closedBall_joinMidCellMap]
      exact mem_subjoin_iff.2 (Or.inr (Or.inr ⟨_, _, ⟨_, hu, rfl⟩, _, hxj', rfl⟩))
    · have hpq := Finset.mem_antidiagonal.1 pq.property
      rcases (abs_eq zero_le_one).1
          (by simpa [mem_sphere_zero_iff_norm, Real.norm_eq_abs] using hr) with hr1 | hrm1
      · refine mem_iUnion₂.2 ⟨pq.val.2, by omega, mem_iUnion.2 ⟨JoinCell.inr j, ?_⟩⟩
        rw [joinCellMap_image_closedBall_inr]; dsimp [joinCellMap, JoinCell.join, joinMidCellMap]
        rw [hr1, joinToI_one, seg_one]; exact ⟨_, ⟨_, hv, rfl⟩, rfl⟩
      · refine mem_iUnion₂.2 ⟨pq.val.1, by omega, mem_iUnion.2 ⟨JoinCell.inl i, ?_⟩⟩
        rw [joinCellMap_image_closedBall_inl]; dsimp [joinCellMap, JoinCell.join, joinMidCellMap]
        rw [hrm1, joinToI_neg_one, seg_zero]; exact ⟨_, ⟨_, hu, rfl⟩, rfl⟩

private lemma iUnion_joinCellMap :
    ⋃ (n : ℕ) (c : JoinCell X Y n), joinCellMap n c '' closedBall 0 1 =
      (univ : Set (TopJoin X Y)) := by
  refine eq_univ_of_forall fun z ↦ ?_; induction z using ind with
  | hinl x =>
    obtain ⟨n, i, hxi⟩ := mem_iUnion₂.1 (CWComplex.union (C := (univ : Set X)) ▸ mem_univ x)
    exact mem_iUnion₂.2 ⟨n, JoinCell.inl i,
      by rw [joinCellMap_image_closedBall_inl]; exact ⟨x, hxi, rfl⟩⟩
  | hinr y =>
    obtain ⟨n, j, hyj⟩ := mem_iUnion₂.1 (CWComplex.union (C := (univ : Set Y)) ▸ mem_univ y)
    exact mem_iUnion₂.2 ⟨n, JoinCell.inr j,
      by rw [joinCellMap_image_closedBall_inr]; exact ⟨y, hyj, rfl⟩⟩
  | hseg t x y =>
    obtain ⟨p, i, hxi⟩ := mem_iUnion₂.1 (CWComplex.union (C := (univ : Set X)) ▸ mem_univ x)
    obtain ⟨q, j, hyj⟩ := mem_iUnion₂.1 (CWComplex.union (C := (univ : Set Y)) ▸ mem_univ y)
    refine mem_iUnion₂.2 ⟨p + q + 1,
      JoinCell.join ⟨(p, q), Finset.mem_antidiagonal.2 rfl⟩ i j, ?_⟩
    change _ ∈ joinMidCellMap _ _ _ '' closedBall 0 1; rw [image_closedBall_joinMidCellMap]
    exact mem_subjoin_iff.2 (Or.inr (Or.inr ⟨t, x, hxi, y, hyj, rfl⟩))

variable [hFinX : RelCWComplex.Finite (univ : Set X)] [hFinY : RelCWComplex.Finite (univ : Set Y)]

private lemma eventually_isEmpty_joinCell :
    ∀ᶠ n in Filter.atTop, IsEmpty (JoinCell X Y n) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X)) (D := ∅)).and
      (FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set Y)) (D := ∅)))
  refine Filter.eventually_atTop.2 ⟨2 * N + 1, fun n hn ↦ ⟨fun c ↦ ?_⟩⟩
  cases n with | zero => omega | succ m =>
    rcases c with i | j | ⟨⟨⟨p, q⟩, hpq⟩, i, j⟩
    · exact (hN (m + 1) (by omega)).1.false i
    · exact (hN (m + 1) (by omega)).2.false j
    · rw [Finset.mem_antidiagonal] at hpq
      rcases le_total N p with hp | hp
      exacts [(hN p hp).1.false i, (hN q (by omega)).2.false j]

private lemma finite_joinCell (n : ℕ) : _root_.Finite (JoinCell X Y n) := by
  have (m : ℕ) : _root_.Finite (cell (univ : Set X) m) := FiniteType.finite_cell m
  have (m : ℕ) : _root_.Finite (cell (univ : Set Y) m) := FiniteType.finite_cell m
  cases n <;> dsimp only [JoinCell] <;> infer_instance

/-- The canonical finite CW-complex structure on `univ : Set (TopJoin X Y)` for finite CW
complexes `(univ : Set X)` and `(univ : Set Y)`. -/
@[instance_reducible]
def cwComplexUniv : CWComplex (univ : Set (TopJoin X Y)) :=
  CWComplex.mkFinite (univ : Set (TopJoin X Y)) (JoinCell X Y) joinCellMap
    eventually_isEmpty_joinCell finite_joinCell
    (fun n c ↦ by induction c using JoinCell.ind with
      | @hinl d _ => let _ := inlRelCW X Y; rw [joinCellMap_inl, inlCellMap]
                     exact source_eq (C := range (@inl X Y)) (D := ∅) d _
      | @hinr d _ => let _ := inrRelCW X Y; rw [joinCellMap_inr, inrCellMap]
                     exact source_eq (C := range (@inr X Y)) (D := ∅) d _
      | hjoin _ _ _ => rfl)
    (fun n c ↦ by induction c using JoinCell.ind with
      | @hinl d _ => let _ := inlRelCW X Y; rw [joinCellMap_inl, inlCellMap]
                     exact continuousOn (C := range (@inl X Y)) (D := ∅) d _
      | @hinr d _ => let _ := inrRelCW X Y; rw [joinCellMap_inr, inrCellMap]
                     exact continuousOn (C := range (@inr X Y)) (D := ∅) d _
      | hjoin pq i j => exact continuousOn_joinMidCellMap pq i j)
    (fun n c ↦ by induction c using JoinCell.ind with
      | @hinl d _ => let _ := inlRelCW X Y; rw [joinCellMap_inl, inlCellMap]
                     exact continuousOn_symm (C := range (@inl X Y)) (D := ∅) d _
      | @hinr d _ => let _ := inrRelCW X Y; rw [joinCellMap_inr, inrCellMap]
                     exact continuousOn_symm (C := range (@inr X Y)) (D := ∅) d _
      | hjoin pq i j => exact continuousOn_symm_joinMidCellMap pq i j)
    pairwiseDisjoint_joinCellMap mapsTo_joinCellMap iUnion_joinCellMap

attribute [instance] cwComplexUniv

/-- The canonical CW-complex structure `TopJoin.cwComplexUniv` on `TopJoin X Y` is finite. -/
instance finite_cwComplexUniv : RelCWComplex.Finite (univ : Set (TopJoin X Y)) where
  eventually_isEmpty_cell := eventually_isEmpty_joinCell
  finite_cell := finite_joinCell

/-- Equivalence identifying the `n`-cells of `TopJoin.cwComplexUniv` with `TopJoin.JoinCell`. -/
def cellJoinEquiv (n : ℕ) : cell (univ : Set (TopJoin X Y)) n ≃ JoinCell X Y n := Equiv.refl _

@[simp]
theorem openCell_cellJoinEquiv_symm_inl (n : ℕ) (i : cell (univ : Set X) n) :
    openCell (C := (univ : Set (TopJoin X Y))) n ((cellJoinEquiv n).symm (JoinCell.inl i)) =
      inl '' openCell (C := (univ : Set X)) n i := joinCellMap_image_ball_inl n i

@[simp]
theorem openCell_cellJoinEquiv_symm_inr (n : ℕ) (j : cell (univ : Set Y) n) :
    openCell (C := (univ : Set (TopJoin X Y))) n ((cellJoinEquiv n).symm (JoinCell.inr j)) =
      inr '' openCell (C := (univ : Set Y)) n j := joinCellMap_image_ball_inr n j

@[simp]
theorem openCell_cellJoinEquiv_symm_join {k : ℕ} (pq : Finset.antidiagonal k)
    (i : cell (univ : Set X) pq.val.1) (j : cell (univ : Set Y) pq.val.2) :
    openCell (C := (univ : Set (TopJoin X Y))) (k + 1)
      ((cellJoinEquiv (k + 1)).symm (JoinCell.join pq i j)) =
      segMid '' ((univ : Set (Ioo (0 : ℝ) 1)) ×ˢ openCell (C := (univ : Set X)) pq.val.1 i ×ˢ
        openCell (C := (univ : Set Y)) pq.val.2 j) :=
  (joinMidCellMap pq i j).image_source_eq_target

@[simp]
theorem closedCell_cellJoinEquiv_symm_inl (n : ℕ) (i : cell (univ : Set X) n) :
    closedCell (C := (univ : Set (TopJoin X Y))) n ((cellJoinEquiv n).symm (JoinCell.inl i)) =
      inl '' closedCell (C := (univ : Set X)) n i := joinCellMap_image_closedBall_inl n i

@[simp]
theorem closedCell_cellJoinEquiv_symm_inr (n : ℕ) (j : cell (univ : Set Y) n) :
    closedCell (C := (univ : Set (TopJoin X Y))) n ((cellJoinEquiv n).symm (JoinCell.inr j)) =
      inr '' closedCell (C := (univ : Set Y)) n j := joinCellMap_image_closedBall_inr n j

@[simp]
theorem closedCell_cellJoinEquiv_symm_join {k : ℕ} (pq : Finset.antidiagonal k)
    (i : cell (univ : Set X) pq.val.1) (j : cell (univ : Set Y) pq.val.2) :
    closedCell (C := (univ : Set (TopJoin X Y))) (k + 1)
      ((cellJoinEquiv (k + 1)).symm (JoinCell.join pq i j)) =
      subjoin (closedCell (C := (univ : Set X)) pq.val.1 i)
        (closedCell (C := (univ : Set Y)) pq.val.2 j) :=
  image_closedBall_joinMidCellMap pq i j

theorem nat_card_cell_cwComplexUniv_zero :
    Nat.card (cell (univ : Set (TopJoin X Y)) 0) =
      Nat.card (cell (univ : Set X) 0) + Nat.card (cell (univ : Set Y) 0) := by
  have : _root_.Finite (cell (univ : Set X) 0) := FiniteType.finite_cell 0
  have : _root_.Finite (cell (univ : Set Y) 0) := FiniteType.finite_cell 0
  rw [Nat.card_congr (cellJoinEquiv 0), JoinCell, Nat.card_sum]

theorem nat_card_cell_cwComplexUniv_succ (k : ℕ) :
    Nat.card (cell (univ : Set (TopJoin X Y)) (k + 1)) =
      Nat.card (cell (univ : Set X) (k + 1)) + Nat.card (cell (univ : Set Y) (k + 1)) +
        ∑ pq ∈ Finset.antidiagonal k,
          Nat.card (cell (univ : Set X) pq.1) * Nat.card (cell (univ : Set Y) pq.2) := by
  have (p : ℕ) : _root_.Finite (cell (univ : Set X) p) := FiniteType.finite_cell p
  have (q : ℕ) : _root_.Finite (cell (univ : Set Y) q) := FiniteType.finite_cell q
  rw [Nat.card_congr (cellJoinEquiv (k + 1)), JoinCell, Nat.card_sum, Nat.card_sum, Nat.card_sigma]
  simp only [Nat.card_prod]; rw [Finset.sum_coe_sort (Finset.antidiagonal k)
    (fun pq ↦ Nat.card (cell (univ : Set X) pq.1) * Nat.card (cell (univ : Set Y) pq.2))]; ring

end CWUniv

section CellSet

variable {X Y : Type u} [TopologicalSpace X] [hX : CWComplex (univ : Set X)]
  [hFinX : RelCWComplex.Finite (univ : Set X)] [TopologicalSpace Y]
  [hY : CWComplex (univ : Set Y)] [hFinY : RelCWComplex.Finite (univ : Set Y)]

private def subjoinCellSet (E : Subcomplex (univ : Set X)) (F : Subcomplex (univ : Set Y)) :
    (n : ℕ) → Set (cell (univ : Set (TopJoin X Y)) n)
  | 0 => {c | match (cellJoinEquiv 0 c) with | Sum.inl i => i ∈ E.I 0 | Sum.inr j => j ∈ F.I 0}
  | k + 1 => {c | match (cellJoinEquiv (k + 1) c) with
      | Sum.inl i => i ∈ E.I (k + 1) | Sum.inr (Sum.inl j) => j ∈ F.I (k + 1)
      | Sum.inr (Sum.inr ⟨pq, i, j⟩) => i ∈ E.I pq.val.1 ∧ j ∈ F.I pq.val.2}

private lemma mem_subjoinCellSet_inl {E : Subcomplex (univ : Set X)}
    {F : Subcomplex (univ : Set Y)} {n : ℕ} {i : cell (univ : Set X) n} :
    (cellJoinEquiv n).symm (JoinCell.inl i) ∈ subjoinCellSet E F n ↔ i ∈ E.I n := by
  cases n <;> rfl

private lemma mem_subjoinCellSet_inr {E : Subcomplex (univ : Set X)}
    {F : Subcomplex (univ : Set Y)} {n : ℕ} {j : cell (univ : Set Y) n} :
    (cellJoinEquiv n).symm (JoinCell.inr j) ∈ subjoinCellSet E F n ↔ j ∈ F.I n := by
  cases n <;> rfl

private lemma mem_subjoinCellSet_join {E : Subcomplex (univ : Set X)}
    {F : Subcomplex (univ : Set Y)} {k : ℕ} {pq : Finset.antidiagonal k}
    {i : cell (univ : Set X) pq.val.1} {j : cell (univ : Set Y) pq.val.2} :
    (cellJoinEquiv (k + 1)).symm (JoinCell.join pq i j) ∈ subjoinCellSet E F (k + 1) ↔
      i ∈ E.I pq.val.1 ∧ j ∈ F.I pq.val.2 := Iff.rfl

end CellSet

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [hX : CWComplex (univ : Set X)]
  [hFinX : RelCWComplex.Finite (univ : Set X)] [TopologicalSpace Y] [T2Space Y]
  [hY : CWComplex (univ : Set Y)] [hFinY : RelCWComplex.Finite (univ : Set Y)]

/-- The **subjoin subcomplex** `E * F` of `TopJoin X Y` associated to subcomplexes `E` of `X`
and `F` of `Y`, with underlying set `TopJoin.subjoin (E : Set X) (F : Set Y)`. -/
def subjoinSubcomplex (E : Subcomplex (univ : Set X)) (F : Subcomplex (univ : Set Y)) :
    Subcomplex (univ : Set (TopJoin X Y)) :=
  CWComplex.Subcomplex.mk' (univ : Set (TopJoin X Y)) (subjoin (E : Set X) (F : Set Y))
    (subjoinCellSet E F)
    (fun n ⟨c, hc⟩ ↦ by
      change closedCell n c ⊆ subjoin (E : Set X) (F : Set Y)
      obtain ⟨c0, rfl⟩ : ∃ c0, (cellJoinEquiv n).symm c0 = c := ⟨cellJoinEquiv n c, by simp⟩
      induction c0 using JoinCell.ind with
      | hinl i =>
        rw [closedCell_cellJoinEquiv_symm_inl]
        exact (image_mono (E.closedCell_subset_of_mem (mem_subjoinCellSet_inl.1 hc))).trans
          (by simpa [subjoin_empty_right] using subjoin_mono Subset.rfl (empty_subset _))
      | hinr j =>
        rw [closedCell_cellJoinEquiv_symm_inr]
        exact (image_mono (F.closedCell_subset_of_mem (mem_subjoinCellSet_inr.1 hc))).trans
          (by simpa [subjoin_empty_left] using subjoin_mono (empty_subset _) Subset.rfl)
      | hjoin pq i j =>
        rw [closedCell_cellJoinEquiv_symm_join]; obtain ⟨hi, hj⟩ := mem_subjoinCellSet_join.1 hc
        exact subjoin_mono (E.closedCell_subset_of_mem hi) (F.closedCell_subset_of_mem hj))
    (by
      ext z; constructor
      · intro hz; obtain ⟨n, ⟨c, hc⟩, hzc⟩ := mem_iUnion₂.1 hz
        obtain ⟨c0, rfl⟩ : ∃ c0, (cellJoinEquiv n).symm c0 = c := ⟨cellJoinEquiv n c, by simp⟩
        induction c0 using JoinCell.ind with
        | @hinl _ i =>
          rw [openCell_cellJoinEquiv_symm_inl] at hzc; obtain ⟨x, hx, rfl⟩ := hzc
          exact inl_mem_subjoin_iff.2 (E.openCell_subset_of_mem (mem_subjoinCellSet_inl.1 hc) hx)
        | @hinr _ j =>
          rw [openCell_cellJoinEquiv_symm_inr] at hzc; obtain ⟨y, hy, rfl⟩ := hzc
          exact inr_mem_subjoin_iff.2 (F.openCell_subset_of_mem (mem_subjoinCellSet_inr.1 hc) hy)
        | hjoin pq i j =>
          rw [openCell_cellJoinEquiv_symm_join] at hzc; obtain ⟨p, hp, rfl⟩ := hzc
          exact (segMid_mem_subjoin_iff p).2
            ⟨E.openCell_subset_of_mem (mem_subjoinCellSet_join.1 hc).1 hp.2.1,
              F.openCell_subset_of_mem (mem_subjoinCellSet_join.1 hc).2 hp.2.2⟩
      · intro hz
        have hinl (x : X) (hx : x ∈ (E : Set X)) : inl x ∈ ⋃ n, ⋃ (c : ↥(subjoinCellSet E F n)),
            openCell (C := (univ : Set (TopJoin X Y))) n c.val := by
          obtain ⟨n, ⟨i, hi⟩, hxi⟩ := mem_iUnion₂.1 (CWComplex.Subcomplex.union (E := E) ▸ hx)
          exact mem_iUnion₂.2 ⟨n, ⟨_, mem_subjoinCellSet_inl.2 hi⟩,
            by rw [openCell_cellJoinEquiv_symm_inl]; exact ⟨x, hxi, rfl⟩⟩
        have hinr (y : Y) (hy : y ∈ (F : Set Y)) : inr y ∈ ⋃ n, ⋃ (c : ↥(subjoinCellSet E F n)),
            openCell (C := (univ : Set (TopJoin X Y))) n c.val := by
          obtain ⟨n, ⟨j, hj⟩, hyj⟩ := mem_iUnion₂.1 (CWComplex.Subcomplex.union (E := F) ▸ hy)
          exact mem_iUnion₂.2 ⟨n, ⟨_, mem_subjoinCellSet_inr.2 hj⟩,
            by rw [openCell_cellJoinEquiv_symm_inr]; exact ⟨y, hyj, rfl⟩⟩
        rcases mem_subjoin_iff.1 hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨t, x, hx, y, hy, rfl⟩
        · exact hinl x hx
        · exact hinr y hy
        · by_cases h0 : t = 0; · subst h0; rw [seg_zero]; exact hinl x hx
          by_cases h1 : t = 1; · subst h1; rw [seg_one]; exact hinr y hy
          obtain ⟨hp, hq⟩ := seg_Ioo_of_ne h0 h1
          obtain ⟨p, ⟨i, hi⟩, hxi⟩ := mem_iUnion₂.1 (CWComplex.Subcomplex.union (E := E) ▸ hx)
          obtain ⟨q, ⟨j, hj⟩, hyj⟩ := mem_iUnion₂.1 (CWComplex.Subcomplex.union (E := F) ▸ hy)
          exact mem_iUnion₂.2 ⟨p + q + 1, ⟨(cellJoinEquiv (p + q + 1)).symm
            (JoinCell.join ⟨(p, q), Finset.mem_antidiagonal.2 rfl⟩ i j),
            mem_subjoinCellSet_join.2 ⟨hi, hj⟩⟩, by
            rw [openCell_cellJoinEquiv_symm_join]
            exact ⟨(⟨(t : ℝ), hp, hq⟩, x, y), ⟨mem_univ _, hxi, hyj⟩, by simp⟩⟩)

@[simp, norm_cast, grind =]
theorem coe_subjoinSubcomplex (E : Subcomplex (univ : Set X)) (F : Subcomplex (univ : Set Y)) :
    (subjoinSubcomplex E F : Set (TopJoin X Y)) = subjoin (E : Set X) (F : Set Y) := by rfl

@[simp, grind =]
theorem subjoinSubcomplex_bot_bot :
    subjoinSubcomplex (⊥ : Subcomplex (univ : Set X)) (⊥ : Subcomplex (univ : Set Y)) = ⊥ :=
  SetLike.coe_injective (by simp)

@[simp, grind =]
theorem subjoinSubcomplex_top_top :
    subjoinSubcomplex (⊤ : Subcomplex (univ : Set X)) (⊤ : Subcomplex (univ : Set Y)) = ⊤ :=
  SetLike.coe_injective (by simp)

theorem subjoinSubcomplex_mono {E₁ E₂ : Subcomplex (univ : Set X)}
    {F₁ F₂ : Subcomplex (univ : Set Y)} (hE : E₁ ≤ E₂) (hF : F₁ ≤ F₂) :
    subjoinSubcomplex E₁ F₁ ≤ subjoinSubcomplex E₂ F₂ :=
  SetLike.coe_subset_coe.1 (subjoin_mono hE hF)

@[simp, grind =]
theorem subjoinSubcomplex_sup_left (E₁ E₂ : Subcomplex (univ : Set X))
    (F : Subcomplex (univ : Set Y)) :
    subjoinSubcomplex (E₁ ⊔ E₂) F = subjoinSubcomplex E₁ F ⊔ subjoinSubcomplex E₂ F :=
  SetLike.coe_injective (by simp)

@[simp, grind =]
theorem subjoinSubcomplex_sup_right (E : Subcomplex (univ : Set X))
    (F₁ F₂ : Subcomplex (univ : Set Y)) :
    subjoinSubcomplex E (F₁ ⊔ F₂) = subjoinSubcomplex E F₁ ⊔ subjoinSubcomplex E F₂ :=
  SetLike.coe_injective (by simp)

@[simp, grind =]
theorem subjoinSubcomplex_inf (E₁ E₂ : Subcomplex (univ : Set X))
    (F₁ F₂ : Subcomplex (univ : Set Y)) :
    subjoinSubcomplex (E₁ ⊓ E₂) (F₁ ⊓ F₂) = subjoinSubcomplex E₁ F₁ ⊓ subjoinSubcomplex E₂ F₂ :=
  SetLike.coe_injective (by simp)

/-- Canonical homeomorphism `TopJoin E F ≃ₜ (subjoinSubcomplex E F : Set (TopJoin X Y))`. -/
def subjoinSubcomplexHomeomorph (E : Subcomplex (univ : Set X)) (F : Subcomplex (univ : Set Y)) :
    TopJoin E F ≃ₜ (subjoinSubcomplex E F : Set (TopJoin X Y)) :=
  have := isCompact_iff_compactSpace.mp (CWComplex.isCompact_of_finite (C := (E : Set X)))
  have := isCompact_iff_compactSpace.mp (CWComplex.isCompact_of_finite (C := (F : Set Y)))
  subjoinHomeomorph (E : Set X) (F : Set Y)

theorem coe_subjoinSubcomplexHomeomorph_apply (E : Subcomplex (univ : Set X))
    (F : Subcomplex (univ : Set Y)) (w : TopJoin E F) :
    (subjoinSubcomplexHomeomorph E F w : TopJoin X Y) =
      map (ContinuousMap.subtypeVal (E : Set X)) (ContinuousMap.subtypeVal (F : Set Y)) w := by rfl

end TopJoin

/-! ### 4. `FiniteCWType` Closure under Joins and Iterated Suspensions -/

namespace TauCeti.FiniteCWType

/-- The topological join of two spaces of finite CW type has finite CW type. -/
instance topJoin {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [hX : TauCeti.FiniteCWType X] [hY : TauCeti.FiniteCWType Y] :
    TauCeti.FiniteCWType (TopJoin X Y) := by
  obtain ⟨X', _, _, C, _, _, ⟨e⟩⟩ := hX.exists_homotopyEquiv
  obtain ⟨Y', _, _, D, _, _, ⟨f⟩⟩ := hY.exists_homotopyEquiv
  let _ := Topology.CWComplex.univOfSubtype C; have := Topology.CWComplex.finite_univOfSubtype C
  let _ := Topology.CWComplex.univOfSubtype D; have := Topology.CWComplex.finite_univOfSubtype D
  exact ((TopJoin.homotopyEquivCongr e f).trans
    (Homeomorph.Set.univ (TopJoin C D)).symm.toHomotopyEquiv).finiteCWType

/-- The unreduced suspension of a space of finite CW type has finite CW type. -/
instance unreducedSuspension {X : Type u} [TopologicalSpace X] [TauCeti.FiniteCWType X] :
    TauCeti.FiniteCWType (TauCeti.UnreducedSuspension X) := by
  let _ : DiscreteTopology (ULift.{u} Bool) := Homeomorph.ulift.symm.discreteTopology
  have : Finite (ULift.{u} Bool) := Finite.of_equiv Bool Equiv.ulift.symm
  exact (TopJoin.homeomorphUnreducedSuspension (X := X)).symm.finiteCWType

/-- Every iterated join power `TopJoin.joinPow X k` of a space of finite CW type has finite CW
type. -/
instance joinPow {X : Type u} [TopologicalSpace X] [TauCeti.FiniteCWType X] :
    ∀ k : ℕ, TauCeti.FiniteCWType (TopJoin.joinPow X k)
  | 0 => inferInstanceAs (TauCeti.FiniteCWType PEmpty.{u + 1})
  | 1 => inferInstanceAs (TauCeti.FiniteCWType X)
  | k + 2 => let _ := joinPow (X := X) (k + 1)
    inferInstanceAs (TauCeti.FiniteCWType (TopJoin (TopJoin.joinPow X (k + 1)) X))

/-- Every iterated unreduced suspension `TopJoin.iterSuspension r X` of a space of finite CW type
has finite CW type. -/
instance iterSuspension {X : Type u} [TopologicalSpace X] [TauCeti.FiniteCWType X] :
    ∀ r : ℕ, TauCeti.FiniteCWType (TopJoin.iterSuspension r X)
  | 0 => inferInstanceAs (TauCeti.FiniteCWType X)
  | r + 1 => let _ := iterSuspension (X := X) r
    inferInstanceAs (TauCeti.FiniteCWType
      (TauCeti.UnreducedSuspension (TopJoin.iterSuspension r X)))

end TauCeti.FiniteCWType

/-! ### 5. Homotopy Extension Property for Endpoint Singletons -/

namespace TopJoin

private lemma endpointWeight_mem_I {s' t : I} : |(t : ℝ) - (1 - (t : ℝ)) * (s' : ℝ)| ≤ 1 := by
  have h0 : 0 ≤ (1 - (t : ℝ)) * (s' : ℝ) := mul_nonneg (sub_nonneg.2 t.property.2) s'.property.1
  have h1 : (1 - (t : ℝ)) * (s' : ℝ) ≤ 1 - (t : ℝ) :=
    mul_le_of_le_one_right (sub_nonneg.2 t.property.2) s'.property.2
  rw [abs_le]; exact ⟨by linarith [t.property.1], by linarith [t.property.2]⟩

private def endpointU1 (s' t : I) : I :=
  ⟨max 0 ((1 - (t : ℝ)) * (s' : ℝ) - (t : ℝ)), le_max_left _ _, max_le zero_le_one
    (by have := (abs_le.1 (endpointWeight_mem_I (s' := s') (t := t))).1; linarith)⟩

private def endpointU2 (s' t : I) : I :=
  ⟨max 0 ((t : ℝ) - (1 - (t : ℝ)) * (s' : ℝ)), le_max_left _ _, max_le zero_le_one
    (by have := (abs_le.1 (endpointWeight_mem_I (s' := s') (t := t))).2; linarith)⟩

private lemma continuous_endpointU1 : Continuous (fun p : I × I ↦ endpointU1 p.1 p.2) :=
  .subtype_mk (.max continuous_const (((continuous_const.sub (continuous_subtypeVal.comp
    continuous_snd)).mul (continuous_subtypeVal.comp continuous_fst)).sub
      (continuous_subtypeVal.comp continuous_snd))) _

private lemma continuous_endpointU2 : Continuous (fun p : I × I ↦ endpointU2 p.1 p.2) :=
  .subtype_mk (.max continuous_const ((continuous_subtypeVal.comp continuous_snd).sub
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).mul
      (continuous_subtypeVal.comp continuous_fst)))) _

private lemma endpointU1_zero_left (t : I) : endpointU1 0 t = 0 := by
  ext; simp [endpointU1, t.property.1]

private lemma endpointU2_zero_left (t : I) : endpointU2 0 t = t := by
  ext; simp [endpointU2, t.property.1]

private lemma endpointU1_zero_right (s' : I) : endpointU1 s' 0 = s' := by
  ext; simp [endpointU1, s'.property.1]

private lemma endpointU2_zero_right (s' : I) : endpointU2 s' 0 = 0 := by
  ext; simp [endpointU2, s'.property.1]

private lemma endpointU1_one_right (s' : I) : endpointU1 s' 1 = 0 := by ext; simp [endpointU1]

private lemma endpointU2_one_right (s' : I) : endpointU2 s' 1 = 1 := by ext; simp [endpointU2]

private lemma endpointU1_eq_zero_or_endpointU2_eq_zero (s' t : I) :
    endpointU1 s' t = 0 ∨ endpointU2 s' t = 0 := by
  rcases le_total ((t : ℝ) - (1 - (t : ℝ)) * (s' : ℝ)) 0 with h | h
  exacts [Or.inr (Subtype.ext (by simp [endpointU2, h])),
    Or.inl (Subtype.ext (by simp [endpointU1, show (1 - (t : ℝ)) * (s' : ℝ) - t ≤ 0 by linarith]))]

/-- If `{x₀}` is closed and has the homotopy extension property in `X`, then `{TopJoin.inl x₀}`
has the homotopy extension property in `TopJoin X Y` (without requiring `T2Space` or compactness).
-/
theorem hasHomotopyExtensionProperty_inl {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} (hX : IsClosed ({x₀} : Set X))
    (hHEP : TauCeti.HasHomotopyExtensionProperty ({x₀} : Set X)) :
    TauCeti.HasHomotopyExtensionProperty ({(inl x₀ : TopJoin X Y)} : Set (TopJoin X Y)) := by
  have hcl : IsClosed ({(inl x₀ : TopJoin X Y)} : Set (TopJoin X Y)) := by
    simpa only [image_singleton] using isClosedEmbedding_inl.isClosedMap {x₀} hX
  obtain ⟨r, hr, hr'⟩ := hHEP.exists_retraction
  let rawR : I × Raw X Y → I × TopJoin X Y := fun p ↦ match p.2 with
    | .inl x => ((r (p.1, x)).1, inl (r (p.1, x)).2)
    | .inr (.inl y) => (0, inr y)
    | .inr (.inr (t, x, y)) =>
      (endpointU1 (r (p.1, x)).1 t, seg (endpointU2 (r (p.1, x)).1 t) (r (p.1, x)).2 y)
  have hrawR : Continuous rawR := by
    have hrp : Continuous (fun p : I × I × X × Y ↦ r (p.1, p.2.2.1)) := r.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    refine Continuous.comp (.sumElim
        ((continuous_fst.comp r.continuous).prodMk
          (continuous_inl.comp (continuous_snd.comp r.continuous)))
        (.sumElim (continuous_const.prodMk (continuous_inr.comp continuous_snd))
          ((continuous_endpointU1.comp ((continuous_fst.comp hrp).prodMk
              (continuous_fst.comp continuous_snd))).prodMk
            (continuous_seg.comp ((continuous_endpointU2.comp ((continuous_fst.comp hrp).prodMk
                (continuous_fst.comp continuous_snd))).prodMk ((continuous_snd.comp hrp).prodMk
              (continuous_snd.comp (continuous_snd.comp continuous_snd))))))))
      ((continuous_id.sumMap Homeomorph.prodSumDistrib.continuous).comp
        Homeomorph.prodSumDistrib.continuous) |>.congr fun ⟨s, raw⟩ ↦ by
        rcases raw with x | y | ⟨t, x, y⟩ <;> rfl
  have hrel (s : I) (a b : Raw X Y) (hab : setoid X Y a b) : rawR (s, a) = rawR (s, b) := by
    rcases a with x₁ | y₁ | ⟨t₁, x₁, y₁⟩ <;> rcases b with x₂ | y₂ | ⟨t₂, x₂, y₂⟩ <;>
      first | (obtain rfl := hab; rfl) | exact hab.elim |
        (rcases hab with ⟨rfl, rfl⟩; simp [rawR, endpointU1_zero_right, endpointU2_zero_right,
          endpointU1_one_right, endpointU2_one_right]) |
        (rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simp [rawR, endpointU1_zero_right, endpointU2_zero_right,
            endpointU1_one_right, endpointU2_one_right])
  let q : Raw X Y → TopJoin X Y := Quotient.mk (setoid X Y)
  let Rfun : I × TopJoin X Y → I × TopJoin X Y :=
    fun p ↦ rawR (p.1, Function.surjInv isQuotientMap_quot_mk.surjective p.2)
  have hRfun (s : I) (a : Raw X Y) : Rfun (s, q a) = rawR (s, a) :=
    hrel s _ a (Quotient.exact (Function.surjInv_eq isQuotientMap_quot_mk.surjective _))
  refine TauCeti.hasHomotopyExtensionProperty_of_retraction hcl (r := ⟨Rfun,
    (isQuotientMap_quot_mk : IsQuotientMap q).continuous_lift_prod_right
      (hrawR.congr fun p ↦ (hRfun p.1 p.2).symm)⟩) (fun ⟨s, z⟩ ↦ ?_) (fun ⟨s, z⟩ hp ↦ ?_)
  · induction z using ind with
    | hinl x =>
      change Rfun (s, q (.inl x)) ∈ _; rw [hRfun, TauCeti.mem_cylinderExtensionDomain_iff]
      rcases TauCeti.mem_cylinderExtensionDomain_iff.1 (hr (s, x)) with h0 | hx0
      exacts [Or.inl h0, Or.inr (by simp [rawR, mem_singleton_iff.1 hx0])]
    | hinr y =>
      change Rfun (s, q (.inr (.inl y))) ∈ _
      rw [hRfun, TauCeti.mem_cylinderExtensionDomain_iff]; exact Or.inl rfl
    | hseg t x y =>
      change Rfun (s, q (.inr (.inr (t, x, y)))) ∈ _
      rw [hRfun, TauCeti.mem_cylinderExtensionDomain_iff]
      rcases TauCeti.mem_cylinderExtensionDomain_iff.1 (hr (s, x)) with h0 | hx0
      · exact Or.inl (by dsimp [rawR]; rw [h0, endpointU1_zero_left])
      · rcases endpointU1_eq_zero_or_endpointU2_eq_zero (r (s, x)).1 t with hu1 | hu2
        · exact Or.inl hu1
        · exact Or.inr (by dsimp [rawR]; rw [hu2, seg_zero, mem_singleton_iff.1 hx0]; rfl)
  · rcases TauCeti.mem_cylinderExtensionDomain_iff.1 hp with rfl | hz
    · induction z using ind with
      | hinl x => change Rfun (0, q (.inl x)) = (0, inl x); rw [hRfun]; dsimp [rawR]
                  rw [hr' (0, x) (TauCeti.zero_mem_cylinderExtensionDomain x)]
      | hinr y => change Rfun (0, q (.inr (.inl y))) = (0, inr y); rw [hRfun]
      | hseg t x y =>
        change Rfun (0, q (.inr (.inr (t, x, y)))) = (0, seg t x y); rw [hRfun]; dsimp [rawR]
        rw [hr' (0, x) (TauCeti.zero_mem_cylinderExtensionDomain x),
          endpointU1_zero_left, endpointU2_zero_left]
    · obtain rfl : z = inl x₀ := hz; change Rfun (s, q (.inl x₀)) = (s, inl x₀)
      rw [hRfun]; dsimp [rawR]; rw [hr' (s, x₀) (TauCeti.mem_cylinderExtensionDomain_of_mem rfl)]

/-- Symmetric endpoint HEP: if `{y₀}` is closed and has the homotopy extension property in `Y`,
then `{TopJoin.inr y₀}` has the homotopy extension property in `TopJoin X Y`. -/
theorem hasHomotopyExtensionProperty_inr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {y₀ : Y} (hY : IsClosed ({y₀} : Set Y))
    (hHEP : TauCeti.HasHomotopyExtensionProperty ({y₀} : Set Y)) :
    TauCeti.HasHomotopyExtensionProperty ({(inr y₀ : TopJoin X Y)} : Set (TopJoin X Y)) := by
  have hcl : IsClosed ({(inl y₀ : TopJoin Y X)} : Set (TopJoin Y X)) := by
    simpa only [image_singleton] using isClosedEmbedding_inl.isClosedMap {y₀} hY
  simpa only [commHomeomorph_inl] using
    TauCeti.HasHomotopyExtensionProperty.of_homeomorph_singleton hcl
      (hasHomotopyExtensionProperty_inl hY hHEP) (commHomeomorph (X := Y) (Y := X))

/-! ### 6. Positive `[Nontrivial]` Non-Vacuity Witness -/

/-- Positive `[Nontrivial]` non-vacuity witness on `S¹ * S¹` (for `S¹ = sphere (0 : EuclideanSpace
ℝ (Fin 2)) 1` equipped with `TauCeti.sphereCWComplex`): `TopJoin S¹ S¹` is nontrivial, carries the
canonical finite CW structure `cwComplexUniv` and `FiniteCWType`, has nontrivial proper subjoin
subcomplexes satisfying the union and intersection identities, and satisfies endpoint HEP at both
`TopJoin.inl` and `TopJoin.inr` of the pole of `S¹`. -/
theorem nontrivial_cwComplex_circle_join_witness :
    let h2 : Fintype.card (Fin 2) = 1 + 1 := rfl
    let _ : CWComplex (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := TauCeti.sphereCWComplex h2
    have _ : RelCWComplex.Finite (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.finite_sphereCWComplex h2
    let S1 := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let _ : CWComplex (univ : Set S1) := Topology.CWComplex.univOfSubtype S1
    have _ : RelCWComplex.Finite (univ : Set S1) := Topology.CWComplex.finite_univOfSubtype S1
    let E₀ : Subcomplex (univ : Set S1) := skeletonLT (univ : Set S1) 1
    let pole : S1 := ⟨TauCeti.spherePole h2, TauCeti.spherePole_mem_sphere h2⟩
    Nontrivial (TopJoin S1 S1) ∧
      RelCWComplex.Finite (univ : Set (TopJoin S1 S1)) ∧
      TauCeti.FiniteCWType (TopJoin S1 S1) ∧
      (⊥ < subjoinSubcomplex E₀ (⊤ : Subcomplex (univ : Set S1)) ∧
        subjoinSubcomplex E₀ (⊤ : Subcomplex (univ : Set S1)) < ⊤) ∧
      (subjoinSubcomplex (E₀ ⊔ ⊤) ⊤ =
          subjoinSubcomplex E₀ ⊤ ⊔ subjoinSubcomplex ⊤ (⊤ : Subcomplex (univ : Set S1)) ∧
        subjoinSubcomplex (E₀ ⊓ ⊤) ⊤ =
          subjoinSubcomplex E₀ ⊤ ⊓ subjoinSubcomplex ⊤ (⊤ : Subcomplex (univ : Set S1))) ∧
      TauCeti.HasHomotopyExtensionProperty ({(inl pole : TopJoin S1 S1)} : Set (TopJoin S1 S1)) ∧
      TauCeti.HasHomotopyExtensionProperty
        ({(inr pole : TopJoin S1 S1)} : Set (TopJoin S1 S1)) := by
  intro h2
  let _ := TauCeti.sphereCWComplex h2; have _ := TauCeti.finite_sphereCWComplex h2
  let S1 := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let _ := Topology.CWComplex.univOfSubtype S1; have _ := Topology.CWComplex.finite_univOfSubtype S1
  let E₀ : Subcomplex (univ : Set S1) := skeletonLT (univ : Set S1) 1
  let pole : S1 := ⟨TauCeti.spherePole h2, TauCeti.spherePole_mem_sphere h2⟩
  have : Nonempty S1 := ⟨pole⟩
  have hsk : (skeletonLT S1 1 : Set (EuclideanSpace ℝ (Fin 2))) = {TauCeti.spherePole h2} :=
    TauCeti.skeletonLT_sphereCWComplex h2 (k := 1) le_rfl (by norm_num)
  obtain ⟨v0⟩ : Nonempty (cell S1 0) :=
    let _ := (TauCeti.finite_sphereCWComplex h2).finite_cell 0
    have : Nat.card (cell S1 0) = 1 := by simpa using TauCeti.nat_card_cell_sphereCWComplex h2 0
    (Nat.card_pos_iff.1 (by omega)).1
  have hv0_eq : RelCWComplex.map (C := S1) 0 v0 ![] = TauCeti.spherePole h2 := by
    simpa [hsk] using
      openCell_subset_skeletonLT (C := S1) 0 v0 (by simp [openCell_zero_eq_singleton])
  have hbot_lt : ⊥ < subjoinSubcomplex E₀ (⊤ : Subcomplex (univ : Set S1)) := by
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    obtain ⟨x, hx⟩ :=
      Topology.CWComplex.exists_mem_skeletonLT_one (C := (univ : Set S1)) ⟨pole, mem_univ _⟩
    have hm : (inl x : TopJoin S1 S1) ∈
        (subjoinSubcomplex E₀ (⊤ : Subcomplex (univ : Set S1)) : Set (TopJoin S1 S1)) :=
      (coe_subjoinSubcomplex E₀ (⊤ : Subcomplex (univ : Set S1))).symm ▸ inl_mem_subjoin_iff.2 hx
    rw [← h] at hm; exact hm
  have hlt_top : subjoinSubcomplex E₀ (⊤ : Subcomplex (univ : Set S1)) < ⊤ := by
    refine lt_of_le_of_ne le_top fun h ↦ ?_
    obtain ⟨c1⟩ : Nonempty (cell S1 1) :=
      let _ := (TauCeti.finite_sphereCWComplex h2).finite_cell 1
      have : Nat.card (cell S1 1) = 1 := by simpa using TauCeti.nat_card_cell_sphereCWComplex h2 1
      (Nat.card_pos_iff.1 (by omega)).1
    let p1 : S1 := ⟨RelCWComplex.map (C := S1) 1 c1 0,
      openCell_subset_complex 1 c1 (map_zero_mem_openCell 1 c1)⟩
    have hp1_not : p1 ∉ (E₀ : Set S1) := fun hp ↦ by
      obtain ⟨m, hm, j, hzm⟩ := CWComplex.mem_skeletonLT_iff.1 hp
      rw [← (Topology.CWComplex.univOfSubtypeCellEquiv S1 m).symm_apply_apply j,
        Topology.CWComplex.openCell_univOfSubtype] at hzm
      have hm' : RelCWComplex.map (C := S1) 1 c1 0 ∈ (skeletonLT S1 1 : Set _) :=
        CWComplex.mem_skeletonLT_iff.2 ⟨m, hm, _, hzm⟩
      rw [hsk, mem_singleton_iff] at hm'
      exact (disjoint_openCell_of_ne (C := S1) (by simp : (⟨1, c1⟩ : Σ n, cell S1 n) ≠
        ⟨0, v0⟩)).notMem_of_mem_left (hm' ▸ map_zero_mem_openCell 1 c1)
          (by rw [openCell_zero_eq_singleton, hv0_eq]; rfl)
    have hin : (inl p1 : TopJoin S1 S1) ∈ (⊤ : Subcomplex (univ : Set (TopJoin S1 S1))) :=
      mem_univ _
    rw [← SetLike.mem_coe, ← h, coe_subjoinSubcomplex, inl_mem_subjoin_iff] at hin
    exact hp1_not hin
  have hhep_pole : TauCeti.HasHomotopyExtensionProperty ({pole} : Set S1) :=
    TauCeti.hasHomotopyExtensionProperty_singleton (D := ∅) (Set.notMem_empty _)
  exact ⟨inferInstance, finite_cwComplexUniv, inferInstance, ⟨hbot_lt, hlt_top⟩, ⟨by simp, by simp⟩,
    hasHomotopyExtensionProperty_inl isClosed_singleton hhep_pole,
    hasHomotopyExtensionProperty_inr isClosed_singleton hhep_pole⟩

end TopJoin

end
