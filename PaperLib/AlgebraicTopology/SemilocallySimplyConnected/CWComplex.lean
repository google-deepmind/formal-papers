module

public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.CellAttachment
public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.HawaiianWinding
public import TauCeti.AlgebraicTopology.UniversalCover.Action
public import TauCeti.Topology.CWComplex.Classical.AdjunctionModel
public import TauCeti.Topology.CWComplex.Classical.Covering
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
public import TauCeti.Topology.CWComplex.Classical.Sigma
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Neighborhood
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.Homotopy.Extension.NDRPair

import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.HomotopyEquiv
import TauCeti.Topology.CWComplex.Classical.CompactSupport
import TauCeti.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Topology.CWComplex.Classical.Zero
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# Semilocal Simple Connectivity and Point Cofibrations for Arbitrary CW Complexes

This module removes the finite-dimensionality restriction from the algebraic-topological bridge
between classical CW complexes and covering-space theory:

1. **Collar-tower neighborhoods and unconditional semilocal simple connectivity**:
   For an arbitrary Hausdorff relative CW complex $(C, D)$ and any open cell $e^{k_0}_{j_0}$, an
   inductive open collar tower `Topology.CWComplex.collarTower` starts at $e^{k_0}_{j_0}$ and
   thickens stage $d$ at stage $d + 1$ inside `TauCeti.skeletonOpenCollar` by preimage under the
   radial push endpoint `TauCeti.skeletonNeighborhoodEndpoint`. Its union
   `Topology.CWComplex.collarUnion` is an open neighborhood of $e^{k_0}_{j_0}$ in $C$
   (`Topology.CWComplex.isOpen_preimage_val_collarUnion`) disjoint from all skeleta of dimension
   strictly below $n \le k_0$ (`Topology.CWComplex.disjoint_collarUnion_skeletonLT`). Every
   compact loop inside `Topology.CWComplex.collarUnion` lands in some finite stage and is
   retracted step by step via `TauCeti.skeletonNeighborhoodHomotopy` into the contractible open
   cell $e^{k_0}_{j_0}$ (`Topology.CWComplex.semilocallySimplyConnectedAt_of_mem_openCell`).
   Consequently every Hausdorff CW complex of arbitrary dimension is semilocally simply connected
   (`Topology.CWComplex.SemilocallySimplyConnectedSpace.of_cwComplex`, with priority-`50`
   instances `Topology.CWComplex.instSemilocallySimplyConnectedSpaceCWComplexAnyDim` and
   `Topology.CWComplex.instSemilocallySimplyConnectedSpaceOfCWComplexUnivAnyDim`), as is every
   space of CW type (`Topology.CWComplex.SemilocallySimplyConnectedSpace.of_cwType`). Every
   path-connected Hausdorff CW complex therefore admits its universal cover as a quotient
   covering map for $\pi_1$, carrying a lifted CW structure
   (`Topology.CWComplex.isQuotientCoveringMap_universalCover_of_cwComplex`,
   `Topology.CWComplex.cwComplexPreimageUniversalCover`).
2. **Universal point homotopy extension property**:
   In any real normed vector space $E$ and for any interior point $y_0 \in B(0, 1)$, the pair
   $(\overline{B}(0, 1), \{y_0\} \cup \partial B(0, 1))$ admits explicit NDR data
   (`Topology.CWComplex.NDRPair.singletonUnionSphereClosedBall`). Combined with upstream singleton
   HEP (`TauCeti.hasHomotopyExtensionProperty_singleton`), every point of any Hausdorff CW complex
   admits NDR data (`Topology.CWComplex.nonempty_ndrPair_singleton_cwComplex`) and every closed
   singleton with HEP is a point of semilocal simple connectivity
   (`Topology.CWComplex.semilocallySimplyConnectedAt_of_hasHomotopyExtensionProperty_singleton`).
3. **Infinite-dimensional CW and non-CW benchmark witnesses**:
   The countable disjoint union of spheres `Topology.CWComplex.infSphereUnion` and the
   path-connected infinite wedge of spheres `Topology.CWComplex.infSphereWedge` provide genuine
   infinite-dimensional CW complexes satisfying semilocal simple connectivity, universal-cover
   quotient covering, and universal point HEP, while `TauCeti.HawaiianEarring` provides a compact
   metrizable locally path-connected non-CW contrast failing semilocal simple connectivity,
   singleton HEP at $0$, and CW type
   (`Topology.CWComplex.HawaiianEarring.non_cw_contrast`).

## Main declarations

* `Topology.CWComplex.lt_norm_radialPush`, `Topology.CWComplex.half_lt_norm_radialPush`: radial
  push estimates on outer shells of closed balls.
* `Topology.CWComplex.collarTower`, `Topology.CWComplex.isOpen_collarTower`,
  `Topology.CWComplex.collarUnion`, `Topology.CWComplex.isOpen_preimage_val_collarUnion`,
  `Topology.CWComplex.disjoint_collarUnion_skeletonLT`,
  `Topology.CWComplex.semilocallySimplyConnectedAt_of_mem_openCell`: inductive open collar
  neighborhoods around open cells.
* `Topology.CWComplex.SemilocallySimplyConnectedSpace.of_cwComplex`,
  `Topology.CWComplex.instSemilocallySimplyConnectedSpaceCWComplexAnyDim`,
  `Topology.CWComplex.instSemilocallySimplyConnectedSpaceOfCWComplexUnivAnyDim`,
  `Topology.CWComplex.SemilocallySimplyConnectedSpace.of_cwType`,
  `Topology.CWComplex.isQuotientCoveringMap_universalCover_of_cwComplex`,
  `Topology.CWComplex.cwComplexPreimageUniversalCover`: unconditional semilocal simple
  connectivity and universal-cover bridge for arbitrary CW complexes.
* `Topology.CWComplex.NDRPair.singletonUnionSphereClosedBall`,
  `Topology.CWComplex.hasHomotopyExtensionProperty_singleton_union_sphere_closedBall`,
  `Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_cwComplex_univ`,
  `Topology.CWComplex.nonempty_ndrPair_singleton_cwComplex`,
  `Topology.CWComplex.semilocallySimplyConnectedAt_of_hasHomotopyExtensionProperty_singleton`:
  explicit ball-union-singleton NDR data and universal point homotopy extension consequences.
* `Topology.CWComplex.infSphereUnion`, `Topology.CWComplex.infSphereUnion_witness`,
  `Topology.CWComplex.infSphereWedge`, `Topology.CWComplex.infSphereWedge_witness`,
  `Topology.CWComplex.HawaiianEarring.not_hasHomotopyExtensionProperty_singleton_zero`,
  `Topology.CWComplex.HawaiianEarring.not_cwType`,
  `Topology.CWComplex.HawaiianEarring.non_cw_contrast`: positive infinite-dimensional CW
  witnesses and negative Hawaiian earring non-CW contrast.

## References

* Jerzy Dydak, *Splitting of homotopy idempotents revisited*, arXiv:2408.02785 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex unitInterval

universe u

namespace Topology.CWComplex

open TauCeti

/-! ### Part 1: Radial Push Estimates on Outer Shells -/

section RadialPushShell

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the strict outer shell `r < ‖y‖ ≤ 1` with `0 < r ≤ 1`, `radialPush r t y` stays strictly
outside radius `r`. -/
theorem lt_norm_radialPush {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {y : E} (hy : r < ‖y‖)
    (hy1 : ‖y‖ ≤ 1) (t : I) : r < ‖radialPush r t y‖ :=
  hy.trans_le (norm_le_norm_radialPush hr hr1 t hy1)

/-- On `2⁻¹ < ‖y‖ ≤ 1`, `radialPush 2⁻¹ t y` remains strictly outside radius `2⁻¹`. -/
theorem half_lt_norm_radialPush {y : E} (hy : (2 : ℝ)⁻¹ < ‖y‖) (hy1 : ‖y‖ ≤ 1) (t : I) :
    (2 : ℝ)⁻¹ < ‖radialPush 2⁻¹ t y‖ :=
  lt_norm_radialPush (by norm_num) (by norm_num) hy hy1 t

end RadialPushShell

/-! ### Part 2: Collar-Tower Neighborhoods and Unconditional Semilocal Simple Connectivity -/

section CollarTower

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  (k₀ : ℕ) (j₀ : cell C k₀)

/-- Inductive open collar tower starting at the open `k₀`-cell `openCell k₀ j₀`: stage `0` is
`openCell k₀ j₀` in `skeletonLT C (k₀ + 1)`, and stage `d + 1` consists of the points of
`skeletonOpenCollar C (k₀ + d + 1)` whose radial push endpoint lands in stage `d`. -/
@[expose] def collarTower : (d : ℕ) → Set (skeletonLT C ((k₀ + d + 1 : ℕ) : ℕ∞) : Set X)
  | 0 => Subtype.val ⁻¹' openCell (C := C) k₀ j₀
  | d + 1 =>
      {z ∈ skeletonOpenCollar C (k₀ + d + 1) |
        (skeletonNeighborhoodEndpoint C (k₀ + d + 1) z : X) ∈
          Subtype.val '' collarTower d}

/-- Definitional formula for stage `0` of `collarTower`. -/
theorem collarTower_zero :
    collarTower C k₀ j₀ 0 =
      (Subtype.val ⁻¹' openCell (C := C) k₀ j₀ :
        Set (skeletonLT C ((k₀ + 0 + 1 : ℕ) : ℕ∞) : Set X)) :=
  rfl

/-- Definitional formula for stage `d + 1` of `collarTower`. -/
theorem collarTower_succ (d : ℕ) :
    collarTower C k₀ j₀ (d + 1) =
      {z ∈ skeletonOpenCollar C (k₀ + d + 1) |
        (skeletonNeighborhoodEndpoint C (k₀ + d + 1) z : X) ∈
          Subtype.val '' collarTower C k₀ j₀ d} :=
  rfl

section

variable {C k₀ j₀}

/-- Membership characterization for stage `0` of `collarTower`. -/
@[simp, grind =]
theorem mem_collarTower_zero_iff {z : (skeletonLT C ((k₀ + 0 + 1 : ℕ) : ℕ∞) : Set X)} :
    z ∈ collarTower C k₀ j₀ 0 ↔ (z : X) ∈ openCell (C := C) k₀ j₀ :=
  Iff.rfl

/-- Membership characterization for stage `d + 1` of `collarTower`. -/
@[simp, grind =]
theorem mem_collarTower_succ_iff (d : ℕ)
    {z : (skeletonLT C ((k₀ + (d + 1) + 1 : ℕ) : ℕ∞) : Set X)} :
    z ∈ collarTower C k₀ j₀ (d + 1) ↔
      z ∈ skeletonOpenCollar C (k₀ + d + 1) ∧
        (skeletonNeighborhoodEndpoint C (k₀ + d + 1) z : X) ∈
          Subtype.val '' collarTower C k₀ j₀ d :=
  Iff.rfl

end

/-- Every stage `collarTower C k₀ j₀ d` is open in `skeletonLT C (k₀ + d + 1)`. -/
theorem isOpen_collarTower : ∀ d : ℕ, IsOpen (collarTower C k₀ j₀ d)
  | 0 => isOpen_preimage_val_openCell k₀ Subset.rfl j₀
  | d + 1 => by
      have ih := isOpen_collarTower d
      let r : C(skeletonOpenCollar C (k₀ + d + 1),
          (skeletonLT C ((k₀ + d + 1 : ℕ) : ℕ∞) : Set X)) :=
        ⟨fun z ↦ ⟨(skeletonNeighborhoodEndpoint C (k₀ + d + 1) z.val : X),
            skeletonNeighborhoodEndpoint_mem z.val
              (skeletonOpenCollar_subset_skeletonNeighborhood C z.property)⟩,
          (continuous_subtypeVal.comp
            ((skeletonNeighborhoodEndpoint C (k₀ + d + 1)).continuous.comp
              continuous_subtypeVal)).subtype_mk _⟩
      have hopen : IsOpen (Subtype.val '' (r ⁻¹' collarTower C k₀ j₀ d) :
          Set (skeletonLT C ((k₀ + (d + 1) + 1 : ℕ) : ℕ∞) : Set X)) :=
        (IsOpen.isOpenEmbedding_subtypeVal
          (isOpen_skeletonOpenCollar C (k₀ + d + 1))).isOpenMap _ (ih.preimage r.continuous)
      convert hopen using 1
      ext z
      simp only [mem_collarTower_succ_iff, mem_image, mem_preimage]
      constructor
      · rintro ⟨hz, w, hw_ct, hzw⟩
        refine ⟨⟨z, hz⟩, ?_, rfl⟩
        convert hw_ct using 1
        exact Subtype.ext hzw.symm
      · rintro ⟨⟨z', hz⟩, hw, rfl⟩
        exact ⟨hz, _, hw, rfl⟩

/-- The ambient image of stage `d` lies in `skeletonLT C (k₀ + d + 1)`. -/
theorem collarTower_val_subset_skeletonLT (d : ℕ) :
    Subtype.val '' collarTower C k₀ j₀ d ⊆
      (skeletonLT C ((k₀ + d + 1 : ℕ) : ℕ∞) : Set X) :=
  Subtype.coe_image_subset _ _

/-- Intersecting stage `d + 1` with `skeletonLT C (k₀ + d + 1)` recovers stage `d`. -/
theorem collarTower_val_inter_skeletonLT_succ (d : ℕ) :
    (Subtype.val '' collarTower C k₀ j₀ (d + 1)) ∩
        (skeletonLT C ((k₀ + d + 1 : ℕ) : ℕ∞) : Set X) =
      Subtype.val '' collarTower C k₀ j₀ d := by
  ext x
  simp only [mem_inter_iff, mem_image, mem_collarTower_succ_iff]
  constructor
  · rintro ⟨⟨z, ⟨_, hz_end⟩, rfl⟩, hx_lt⟩
    have hfix : (skeletonNeighborhoodEndpoint C (k₀ + d + 1) z : X) = (z : X) :=
      congrArg Subtype.val (skeletonNeighborhoodEndpoint_apply_of_mem (n := k₀ + d + 1) z hx_lt)
    rwa [hfix] at hz_end
  · rintro ⟨z, hz_ct, rfl⟩
    have hz_next : (z : X) ∈ (skeletonLT C ((k₀ + (d + 1) + 1 : ℕ) : ℕ∞) : Set X) :=
      skeletonLT_mono (by exact_mod_cast Nat.le_succ (k₀ + d + 1)) z.property
    have hz_col : (⟨z.val, hz_next⟩ : (skeletonLT C ((k₀ + (d + 1) + 1 : ℕ) : ℕ∞) : Set X)) ∈
        skeletonOpenCollar C (k₀ + d + 1) :=
      mem_skeletonOpenCollar_of_mem_skeletonLT C z.property
    refine ⟨⟨⟨z.val, hz_next⟩, ⟨hz_col, ?_⟩, rfl⟩, z.property⟩
    have hfix : (skeletonNeighborhoodEndpoint C (k₀ + d + 1)
        (⟨z.val, hz_next⟩ : (skeletonLT C ((k₀ + (d + 1) + 1 : ℕ) : ℕ∞) : Set X)) : X) =
        (z : X) :=
      congrArg Subtype.val
        (skeletonNeighborhoodEndpoint_apply_of_mem (n := k₀ + d + 1) ⟨z.val, hz_next⟩ z.property)
    rw [hfix]
    exact ⟨z, hz_ct, rfl⟩

/-- The ambient images of `collarTower C k₀ j₀` form a monotone sequence. -/
theorem collarTower_val_mono {d' d : ℕ} (h : d' ≤ d) :
    Subtype.val '' collarTower C k₀ j₀ d' ⊆ Subtype.val '' collarTower C k₀ j₀ d := by
  induction h with
  | refl => exact Subset.rfl
  | @step m _ ih =>
      exact ih.trans <| by
        rw [← collarTower_val_inter_skeletonLT_succ C k₀ j₀ m]
        exact inter_subset_left

/-- For `d' ≤ d`, intersecting stage `d` with `skeletonLT C (k₀ + d' + 1)` recovers stage `d'`. -/
theorem collarTower_val_inter_skeletonLT {d' d : ℕ} (h : d' ≤ d) :
    (Subtype.val '' collarTower C k₀ j₀ d) ∩
        (skeletonLT C ((k₀ + d' + 1 : ℕ) : ℕ∞) : Set X) =
      Subtype.val '' collarTower C k₀ j₀ d' := by
  induction h with
  | refl => exact inter_eq_left.2 (collarTower_val_subset_skeletonLT C k₀ j₀ d')
  | @step m hm ih =>
      have hsub : (skeletonLT C ((k₀ + d' + 1 : ℕ) : ℕ∞) : Set X) ⊆
          (skeletonLT C ((k₀ + m + 1 : ℕ) : ℕ∞) : Set X) :=
        skeletonLT_mono (by exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left hm k₀) 1)
      calc
        (Subtype.val '' collarTower C k₀ j₀ (m + 1)) ∩
            (skeletonLT C ((k₀ + d' + 1 : ℕ) : ℕ∞) : Set X)
          = (Subtype.val '' collarTower C k₀ j₀ (m + 1)) ∩
              ((skeletonLT C ((k₀ + m + 1 : ℕ) : ℕ∞) : Set X) ∩
                (skeletonLT C ((k₀ + d' + 1 : ℕ) : ℕ∞) : Set X)) := by
            rw [inter_eq_right.2 hsub]
        _ = ((Subtype.val '' collarTower C k₀ j₀ (m + 1)) ∩
              (skeletonLT C ((k₀ + m + 1 : ℕ) : ℕ∞) : Set X)) ∩
              (skeletonLT C ((k₀ + d' + 1 : ℕ) : ℕ∞) : Set X) := by
            rw [← inter_assoc]
        _ = (Subtype.val '' collarTower C k₀ j₀ m) ∩
              (skeletonLT C ((k₀ + d' + 1 : ℕ) : ℕ∞) : Set X) := by
            rw [collarTower_val_inter_skeletonLT_succ C k₀ j₀ m]
        _ = Subtype.val '' collarTower C k₀ j₀ d' := ih

/-- Every stage of `collarTower C k₀ j₀` is disjoint from `skeletonLT C n` for all `n ≤ k₀`. -/
theorem disjoint_collarTower_val_skeletonLT {n : ℕ} (hn : n ≤ k₀) (d : ℕ) :
    Disjoint (Subtype.val '' collarTower C k₀ j₀ d) (skeletonLT C (n : ℕ∞) : Set X) := by
  have hsub : (skeletonLT C (n : ℕ∞) : Set X) ⊆
      (skeletonLT C ((k₀ + 0 + 1 : ℕ) : ℕ∞) : Set X) :=
    skeletonLT_mono (by exact_mod_cast hn.trans (Nat.le_succ k₀))
  refine disjoint_iff_inter_eq_empty.2 ?_
  calc
    (Subtype.val '' collarTower C k₀ j₀ d) ∩ (skeletonLT C (n : ℕ∞) : Set X)
      = (Subtype.val '' collarTower C k₀ j₀ d) ∩
          ((skeletonLT C ((k₀ + 0 + 1 : ℕ) : ℕ∞) : Set X) ∩
            (skeletonLT C (n : ℕ∞) : Set X)) := by
          rw [inter_eq_right.2 hsub]
    _ = ((Subtype.val '' collarTower C k₀ j₀ d) ∩
          (skeletonLT C ((k₀ + 0 + 1 : ℕ) : ℕ∞) : Set X)) ∩
          (skeletonLT C (n : ℕ∞) : Set X) := by
          rw [← inter_assoc]
    _ = (Subtype.val '' collarTower C k₀ j₀ 0) ∩ (skeletonLT C (n : ℕ∞) : Set X) := by
          rw [collarTower_val_inter_skeletonLT C k₀ j₀ (Nat.zero_le d)]
    _ = openCell (C := C) k₀ j₀ ∩ (skeletonLT C (n : ℕ∞) : Set X) := by
          congr 1
          ext x
          simp only [mem_image, mem_collarTower_zero_iff]
          exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦
            ⟨⟨x, openCell_subset_skeletonLT k₀ j₀ hx⟩, hx, rfl⟩⟩
    _ = ∅ := ((disjoint_skeletonLT_openCell (by exact_mod_cast hn)).symm).inter_eq

/-- The union of all stages of `collarTower C k₀ j₀` in the ambient space `X`. -/
@[expose] def collarUnion : Set X :=
  ⋃ d : ℕ, Subtype.val '' collarTower C k₀ j₀ d

/-- Defining union formula for `collarUnion`. -/
theorem collarUnion_def :
    collarUnion C k₀ j₀ = ⋃ d : ℕ, Subtype.val '' collarTower C k₀ j₀ d :=
  rfl

section

variable {C k₀ j₀}

/-- Membership characterization for `collarUnion`. -/
@[simp, grind =]
theorem mem_collarUnion_iff {x : X} :
    x ∈ collarUnion C k₀ j₀ ↔ ∃ d : ℕ, x ∈ Subtype.val '' collarTower C k₀ j₀ d :=
  mem_iUnion

end

/-- The initial open cell `openCell k₀ j₀` is contained in `collarUnion C k₀ j₀`. -/
theorem openCell_subset_collarUnion : openCell (C := C) k₀ j₀ ⊆ collarUnion C k₀ j₀ := by
  intro x hx
  exact mem_collarUnion_iff.2 ⟨0, ⟨⟨x, openCell_subset_skeletonLT k₀ j₀ hx⟩, hx, rfl⟩⟩

/-- `collarUnion C k₀ j₀` is a subset of the complex `C`. -/
theorem collarUnion_subset_complex : collarUnion C k₀ j₀ ⊆ C :=
  iUnion_subset fun d ↦
    (collarTower_val_subset_skeletonLT C k₀ j₀ d).trans (skeletonLT C _).subset_complex

/-- Intersecting `collarUnion C k₀ j₀` with `skeletonLT C (k₀ + d + 1)` recovers stage `d`. -/
theorem collarUnion_inter_skeletonLT (d : ℕ) :
    collarUnion C k₀ j₀ ∩ (skeletonLT C ((k₀ + d + 1 : ℕ) : ℕ∞) : Set X) =
      Subtype.val '' collarTower C k₀ j₀ d := by
  rw [collarUnion_def, iUnion_inter]
  refine subset_antisymm (iUnion_subset fun m ↦ ?_) ?_
  · rcases le_total m d with hmd | hdm
    · exact inter_subset_left.trans (collarTower_val_mono C k₀ j₀ hmd)
    · rw [collarTower_val_inter_skeletonLT C k₀ j₀ hdm]
  · refine subset_iUnion_of_subset d ?_
    rw [inter_eq_left.2 (collarTower_val_subset_skeletonLT C k₀ j₀ d)]

/-- `collarUnion C k₀ j₀` is disjoint from `skeletonLT C n` for every `n ≤ k₀`, and in
particular from the base `D`. -/
theorem disjoint_collarUnion_skeletonLT {n : ℕ} (hn : n ≤ k₀) :
    Disjoint (collarUnion C k₀ j₀) (skeletonLT C (n : ℕ∞) : Set X) :=
  disjoint_iUnion_left.2 fun d ↦ disjoint_collarTower_val_skeletonLT C k₀ j₀ hn d

/-- `collarUnion C k₀ j₀` is open in the relative CW complex `C`. -/
theorem isOpen_preimage_val_collarUnion :
    IsOpen (Subtype.val ⁻¹' collarUnion C k₀ j₀ : Set C) := by
  have hclosed : IsClosed (C \ collarUnion C k₀ j₀) := by
    refine (RelCWComplex.closed C (C \ collarUnion C k₀ j₀) sdiff_subset).2 ⟨fun m j ↦ ?_, ?_⟩
    · set S := (skeletonLT C ((k₀ + m + 1 : ℕ) : ℕ∞) : Set X)
      have hcell_sub : closedCell (C := C) m j ⊆ S :=
        (closedCell_subset_skeletonLT m j).trans
          (skeletonLT_mono (by exact_mod_cast (by omega : m + 1 ≤ k₀ + m + 1)))
      have hcomp_closed : IsClosed (S \ Subtype.val '' collarTower C k₀ j₀ m) := by
        have hc : IsClosed ((collarTower C k₀ j₀ m)ᶜ) :=
          (isOpen_collarTower C k₀ j₀ m).isClosed_compl
        have himg : IsClosed (Subtype.val '' (collarTower C k₀ j₀ m)ᶜ) :=
          (skeletonLT C ((k₀ + m + 1 : ℕ) : ℕ∞)).closed.isClosedEmbedding_subtypeVal.isClosedMap _
            hc
        convert himg using 1
        ext x
        simp only [mem_sdiff, mem_image, mem_compl_iff]
        constructor
        · rintro ⟨hxS, hxnot⟩
          exact ⟨⟨x, hxS⟩, fun hct ↦ hxnot ⟨⟨x, hxS⟩, hct, rfl⟩, rfl⟩
        · rintro ⟨w, hxnot, rfl⟩
          exact ⟨w.property, fun ⟨w', hct, hEq⟩ ↦ hxnot ((Subtype.ext hEq) ▸ hct)⟩
      have heq : (C \ collarUnion C k₀ j₀) ∩ closedCell (C := C) m j =
          closedCell (C := C) m j ∩ (S \ Subtype.val '' collarTower C k₀ j₀ m) := by
        ext x
        simp only [mem_inter_iff, mem_sdiff]
        constructor
        · rintro ⟨⟨_, hxU⟩, hxc⟩
          refine ⟨hxc, hcell_sub hxc, fun hct ↦ hxU ?_⟩
          exact mem_collarUnion_iff.2 ⟨m, hct⟩
        · rintro ⟨hxc, hxS, hxct⟩
          refine ⟨⟨closedCell_subset_complex m j hxc, fun hxU ↦ hxct ?_⟩, hxc⟩
          rw [← collarUnion_inter_skeletonLT C k₀ j₀ m]
          exact ⟨hxU, hxS⟩
      rw [heq]
      exact isClosed_closedCell.inter hcomp_closed
    · have hdisj : Disjoint (collarUnion C k₀ j₀) D := by
        simpa [skeletonLT_zero_eq_base] using
          disjoint_collarUnion_skeletonLT C k₀ j₀ (Nat.zero_le k₀)
      have heq : (C \ collarUnion C k₀ j₀) ∩ D = D := by
        ext x
        simp only [mem_inter_iff, mem_sdiff, and_iff_right_iff_imp]
        intro hxD
        exact ⟨base_subset_complex hxD, hdisj.notMem_of_mem_right hxD⟩
      rw [heq]
      exact isClosedBase C
  have hpre : (Subtype.val ⁻¹' collarUnion C k₀ j₀ : Set C)ᶜ =
      Subtype.val ⁻¹' (C \ collarUnion C k₀ j₀) := by
    ext ⟨x, hx⟩
    simp
  rw [← isClosed_compl_iff, hpre]
  exact hclosed.preimage continuous_subtypeVal

variable {k₀ j₀}

/-- Any loop in `C` based at `x₀ ∈ openCell k₀ j₀` whose image stays inside stage `N` of
`collarTower C k₀ j₀` is null-homotopic in `C`, by `N` iterated applications of
`skeletonNeighborhoodHomotopy` down to the contractible cell `openCell k₀ j₀`. -/
private theorem nullhomotopic_of_mem_collarTower (x₀ : C)
    (hx₀ : (x₀ : X) ∈ openCell (C := C) k₀ j₀) :
    ∀ (N : ℕ) (γ : Path x₀ x₀),
      (∀ t, (γ t : X) ∈ Subtype.val '' collarTower C k₀ j₀ N) →
      γ.Homotopic (Path.refl x₀)
  | 0, γ, hγ => by
      have hopen : ∀ t, (γ t : X) ∈ openCell (C := C) k₀ j₀ := fun t ↦ by
        obtain ⟨_, hw, hEq⟩ := hγ t
        exact hEq ▸ hw
      let e := openCellHomeomorph (C := C) k₀ j₀
      have hcontract : ContractibleSpace (ball (0 : Fin k₀ → ℝ) 1) :=
        (convex_ball (0 : Fin k₀ → ℝ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
      have hsc_open : SimplyConnectedSpace (openCell (C := C) k₀ j₀) :=
        e.symm.toHomotopyEquiv.simplyConnectedSpace
      let p₀ : openCell (C := C) k₀ j₀ := ⟨(x₀ : X), hx₀⟩
      let γo : Path p₀ p₀ :=
        { toFun t := ⟨(γ t : X), hopen t⟩
          continuous_toFun := (continuous_subtypeVal.comp γ.continuous).subtype_mk _
          source' := Subtype.ext (congrArg (fun p : C ↦ (p : X)) γ.source)
          target' := Subtype.ext (congrArg (fun p : C ↦ (p : X)) γ.target) }
      obtain ⟨F⟩ := @SimplyConnectedSpace.paths_homotopic _ _ hsc_open p₀ p₀ γo (Path.refl p₀)
      let inc : C(openCell (C := C) k₀ j₀, C) :=
        ⟨fun p ↦ ⟨p.val, openCell_subset_complex k₀ j₀ p.property⟩,
          continuous_subtypeVal.subtype_mk _⟩
      exact ⟨(F.map inc).cast (by ext t; rfl) (by ext t; rfl)⟩
  | N + 1, γ, hγ => by
      have hx₀_mem : (x₀ : X) ∈ (skeletonLT C ((k₀ + (N + 1) + 1 : ℕ) : ℕ∞) : Set X) :=
        (openCell_subset_skeletonLT k₀ j₀).trans
          (skeletonLT_mono (by exact_mod_cast (by omega : k₀ + 1 ≤ k₀ + (N + 1) + 1))) hx₀
      let x₀_sk : (skeletonLT C ((k₀ + (N + 1) + 1 : ℕ) : ℕ∞) : Set X) := ⟨(x₀ : X), hx₀_mem⟩
      have hsk (t : I) : (γ t : X) ∈
          (skeletonLT C ((k₀ + (N + 1) + 1 : ℕ) : ℕ∞) : Set X) :=
        collarTower_val_subset_skeletonLT C k₀ j₀ (N + 1) (hγ t)
      let α : Path x₀_sk x₀_sk :=
        { toFun t := ⟨(γ t : X), hsk t⟩
          continuous_toFun := (continuous_subtypeVal.comp γ.continuous).subtype_mk _
          source' := Subtype.ext (congrArg (fun p : C ↦ (p : X)) γ.source)
          target' := Subtype.ext (congrArg (fun p : C ↦ (p : X)) γ.target) }
      have hα_ct (t : I) : α t ∈ collarTower C k₀ j₀ (N + 1) := by
        obtain ⟨z, hz, hEq⟩ := hγ t
        have hz_eq : z = α t := Subtype.ext hEq
        exact hz_eq ▸ hz
      have hx₀_prev : (x₀_sk : X) ∈ (skeletonLT C ((k₀ + N + 1 : ℕ) : ℕ∞) : Set X) :=
        (openCell_subset_skeletonLT k₀ j₀).trans
          (skeletonLT_mono (by exact_mod_cast (by omega : k₀ + 1 ≤ k₀ + N + 1))) hx₀
      have hfix (s : I) :
          skeletonNeighborhoodHomotopy C (k₀ + N + 1) (s, x₀_sk) = x₀_sk :=
        skeletonNeighborhoodHomotopy_apply_of_mem s x₀_sk hx₀_prev
      have hend_fix : skeletonNeighborhoodEndpoint C (k₀ + N + 1) x₀_sk = x₀_sk := by
        rw [← (skeletonNeighborhoodHomotopy C (k₀ + N + 1)).apply_one]
        exact hfix 1
      let γ' : Path x₀ x₀ :=
        { toFun t := ⟨(skeletonNeighborhoodEndpoint C (k₀ + N + 1) (α t) : X),
            (skeletonLT C _).subset_complex
              (skeletonNeighborhoodEndpoint C (k₀ + N + 1) (α t)).property⟩
          continuous_toFun := (continuous_subtypeVal.comp
            ((skeletonNeighborhoodEndpoint C (k₀ + N + 1)).continuous.comp
              α.continuous)).subtype_mk _
          source' := by
            ext
            change (skeletonNeighborhoodEndpoint C (k₀ + N + 1) (α 0) : X) = (x₀ : X)
            rw [α.source, hend_fix]
          target' := by
            ext
            change (skeletonNeighborhoodEndpoint C (k₀ + N + 1) (α 1) : X) = (x₀ : X)
            rw [α.target, hend_fix] }
      have hhom : γ.Homotopic γ' :=
        ⟨{ toFun p := ⟨(skeletonNeighborhoodHomotopy C (k₀ + N + 1) (p.1, α p.2) : X),
              (skeletonLT C _).subset_complex
                (skeletonNeighborhoodHomotopy C (k₀ + N + 1) (p.1, α p.2)).property⟩
           continuous_toFun := by fun_prop
           map_zero_left t := by ext; simp [α]
           map_one_left t := by
             ext
             change (skeletonNeighborhoodHomotopy C (k₀ + N + 1) (1, α t) : X) = _
             rw [(skeletonNeighborhoodHomotopy C (k₀ + N + 1)).apply_one]
             rfl
           prop' s t ht := by
             rcases ht with rfl | ht
             · ext
               change (skeletonNeighborhoodHomotopy C (k₀ + N + 1) (s, α 0) : X) = (γ 0 : X)
               rw [α.source, hfix s, γ.source]
             · rw [mem_singleton_iff] at ht
               subst ht
               ext
               change (skeletonNeighborhoodHomotopy C (k₀ + N + 1) (s, α 1) : X) = (γ 1 : X)
               rw [α.target, hfix s, γ.target] }⟩
      have hγ' : ∀ t, (γ' t : X) ∈ Subtype.val '' collarTower C k₀ j₀ N := fun t ↦
        ((mem_collarTower_succ_iff N).1 (hα_ct t)).2
      exact hhom.trans (nullhomotopic_of_mem_collarTower x₀ hx₀ N γ' hγ')

/-- Any point lying in an open cell `openCell k₀ j₀` of a Hausdorff relative CW complex `(C, D)`
is a point of semilocal simple connectivity of `C`. -/
theorem semilocallySimplyConnectedAt_of_mem_openCell (x₀ : C)
    (hx₀ : (x₀ : X) ∈ openCell (C := C) k₀ j₀) :
    SemilocallySimplyConnectedAt x₀ := by
  refine semilocallySimplyConnectedAt_iff.2
    ⟨Subtype.val ⁻¹' collarUnion C k₀ j₀,
      isOpen_preimage_val_collarUnion C k₀ j₀,
      openCell_subset_collarUnion C k₀ j₀ hx₀, fun γ hγ ↦ ?_⟩
  let K : Set X := range fun t : I ↦ (γ t : X)
  have hK_cpt : IsCompact K := isCompact_range (continuous_subtypeVal.comp γ.continuous)
  have hK_sub : K ⊆ C := by
    rintro _ ⟨t, rfl⟩
    exact (γ t).property
  obtain ⟨N, hN⟩ := exists_subset_skeletonLT_of_isCompact hK_cpt hK_sub
  refine nullhomotopic_of_mem_collarTower C x₀ hx₀ N γ fun t ↦ ?_
  rw [← collarUnion_inter_skeletonLT C k₀ j₀ N]
  refine ⟨hγ ⟨t, rfl⟩, skeletonLT_mono ?_ (hN ⟨t, rfl⟩)⟩
  exact_mod_cast (by omega : N ≤ k₀ + N + 1)

/-- **Every Hausdorff CW complex (without any finite-dimensionality assumption) is semilocally
simply connected.** -/
theorem SemilocallySimplyConnectedSpace.of_cwComplex (C : Set X) [CWComplex C] :
    SemilocallySimplyConnectedSpace C := by
  refine ⟨fun x₀ ↦ ?_⟩
  have hx₀ : (x₀ : X) ∈ ⋃ (n : ℕ) (j : cell C n), openCell (C := C) n j := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact x₀.property
  obtain ⟨k₀, j₀, hk₀⟩ := mem_iUnion₂.1 hx₀
  exact semilocallySimplyConnectedAt_of_mem_openCell C x₀ hk₀

/-- Any Hausdorff CW complex of arbitrary dimension is semilocally simply connected. Registered as a
scoped instance at priority `50` inside `Topology.CWComplex`. -/
scoped instance (priority := 50) instSemilocallySimplyConnectedSpaceCWComplexAnyDim (C : Set X)
    [CWComplex C] : SemilocallySimplyConnectedSpace C :=
  SemilocallySimplyConnectedSpace.of_cwComplex C

/-- Any Hausdorff space carrying a CW structure on `Set.univ` (of arbitrary dimension) is
semilocally simply connected. Registered as a scoped instance at priority `50` inside
`Topology.CWComplex`. -/
scoped instance (priority := 50) instSemilocallySimplyConnectedSpaceOfCWComplexUnivAnyDim
    [CWComplex (@univ X)] : SemilocallySimplyConnectedSpace X :=
  (Homeomorph.Set.univ X).symm.toHomotopyEquiv.semilocallySimplyConnectedSpace

/-- Every space of CW type (homotopy equivalent to a Hausdorff CW complex of arbitrary dimension)
is semilocally simply connected. -/
theorem SemilocallySimplyConnectedSpace.of_cwType {Y : Type u} [TopologicalSpace Y]
    (hY : CWType Y) : SemilocallySimplyConnectedSpace Y := by
  obtain ⟨Z, _, _, C, _, ⟨e⟩⟩ := hY.exists_homotopyEquiv
  have := SemilocallySimplyConnectedSpace.of_cwComplex C
  exact e.semilocallySimplyConnectedSpace

/-- For any path-connected Hausdorff space carrying a CW structure on `Set.univ` (of arbitrary
dimension), the universal-cover projection is a quotient covering map for the fundamental group. -/
theorem isQuotientCoveringMap_universalCover_of_cwComplex [CWComplex (@univ X)]
    [PathConnectedSpace X] (x₀ : X) :
    IsQuotientCoveringMap (UniversalCover.proj : UniversalCover x₀ → X) (FundamentalGroup X x₀) :=
  UniversalCover.isQuotientCoveringMap

/-- For any Hausdorff space carrying a CW structure on `Set.univ` (of arbitrary dimension), the
universal cover carries the lifted CW structure over `Set.univ`. -/
@[instance_reducible]
def cwComplexPreimageUniversalCover [CWComplex (@univ X)] (x₀ : X) :
    CWComplex (univ : Set (UniversalCover x₀)) :=
  cwComplexPreimage (univ : Set X) (UniversalCover.isCoveringMap x₀)

/-- For any Hausdorff space carrying a CW structure on `Set.univ`, the universal cover is simply
connected (and its lifted CW structure makes `UniversalCover.proj` cellular). -/
theorem simplyConnectedSpace_and_isCellular_universalCover_of_cwComplex [CWComplex (@univ X)]
    (x₀ : X) :
    let _ := cwComplexPreimageUniversalCover x₀
    have _ := (UniversalCover.isCoveringMap x₀).t2Space
    SimplyConnectedSpace (UniversalCover x₀) ∧
      IsCellular (univ : Set (UniversalCover x₀)) (univ : Set X)
        (TopCat.ofHom ⟨(univ : Set X).restrictPreimage (UniversalCover.proj (x₀ := x₀)),
          (UniversalCover.isCoveringMap x₀).continuous.restrictPreimage⟩) :=
  ⟨UniversalCover.simplyConnectedSpace x₀,
    isCellular_restrictPreimage (univ : Set X) (UniversalCover.isCoveringMap x₀)⟩

end CollarTower

/-! ### Part 3: Ball NDR Data and Universal Point Homotopy Extension Property -/

section PointHEP

private theorem norm_lt_of_mem_ball_half {E : Type*} [NormedAddCommGroup E]
    {y₀ y : E} (hy : y ∈ ball y₀ ((1 - ‖y₀‖) / 2)) :
    ‖y‖ < 1 - (1 - ‖y₀‖) / 2 := by
  have htri : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by
    calc ‖y‖ = ‖(y - y₀) + y₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
  have hdist : ‖y - y₀‖ < (1 - ‖y₀‖) / 2 := mem_ball_iff_norm.1 hy
  linarith

private theorem mem_ball_of_linear_to_center {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y₀ y : E} {δ : ℝ} (hδ : 0 < δ) (hy : y ∈ ball y₀ δ) (t : I) :
    (1 - (t : ℝ)) • y + (t : ℝ) • y₀ ∈ ball y₀ δ := by
  rw [mem_ball_iff_norm] at hy ⊢
  have hsub : ((1 - (t : ℝ)) • y + (t : ℝ) • y₀) - y₀ = (1 - (t : ℝ)) • (y - y₀) := by module
  rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.property.2)]
  rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
  · simp [ht1, hδ]
  · calc (1 - (t : ℝ)) * ‖y - y₀‖ ≤ 1 * ‖y - y₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith [t.property.1]) (norm_nonneg _)
      _ < δ := by simpa using hy

/-- Explicit NDR data on the closed unit ball `closedBall (0 : E) 1` for `{y₀} ∪ sphere (0 : E) 1`
around any interior point `y₀ ∈ ball (0 : E) 1` of an arbitrary real normed vector space `E`. -/
def NDRPair.singletonUnionSphereClosedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) 1) :
    NDRPair (Subtype.val ⁻¹' ({y₀} ∪ sphere (0 : E) 1) : Set (closedBall (0 : E) 1)) := by
  classical
  have hy₀_lt : ‖y₀‖ < 1 := mem_ball_zero_iff.1 hy₀
  let δ : ℝ := (1 - ‖y₀‖) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let R : ℝ := 1 - δ
  have hR_pos : 0 < R := by dsimp [R, δ]; linarith [norm_nonneg y₀]
  have hR_le : R ≤ 1 := by dsimp [R]; linarith
  let A : Set (closedBall (0 : E) 1) := Subtype.val ⁻¹' ({y₀} ∪ sphere (0 : E) 1)
  let U : Set (closedBall (0 : E) 1) := Subtype.val ⁻¹' (ball y₀ δ ∪ {y : E | R < ‖y‖})
  have hAU : A ⊆ U := by
    rintro x (rfl | hx)
    · exact Or.inl (mem_ball_self hδ_pos)
    · rw [mem_sphere_zero_iff_norm] at hx
      exact Or.inr (by change R < ‖(x : E)‖; linarith)
  have hU_split : ∀ x : U, (x.val : E) ∈ ball y₀ δ ↔ ¬ R < ‖(x.val : E)‖ := fun x ↦ by
    constructor
    · intro hx hR
      dsimp [R, δ] at hR
      dsimp [δ] at hx
      linarith [norm_lt_of_mem_ball_half hx]
    · intro hR
      exact (x.property).resolve_right hR
  have hU_clopen : IsClopen {p : I × U | (p.2.val : E) ∈ ball y₀ δ} := by
    refine ⟨?_, ?_⟩
    · have heq : {p : I × U | (p.2.val : E) ∈ ball y₀ δ} =
          {p : I × U | R < ‖(p.2.val : E)‖}ᶜ := by
        ext p
        exact hU_split p.2
      rw [heq, isClosed_compl_iff]
      exact isOpen_Ioi.preimage (continuous_norm.comp (continuous_subtypeVal.comp
        (continuous_subtypeVal.comp continuous_snd)))
    · exact isOpen_ball.preimage (continuous_subtypeVal.comp
        (continuous_subtypeVal.comp continuous_snd))
  let hfun : I × U → E := fun p ↦
    if (p.2.val : E) ∈ ball y₀ δ then
      (1 - (p.1 : ℝ)) • (p.2.val : E) + (p.1 : ℝ) • y₀
    else
      radialPush R p.1 (p.2.val : E)
  have hfun_cont : Continuous hfun := by
    refine Continuous.if (fun p hp ↦ ?_) ?_ ?_
    · rw [hU_clopen.frontier_eq] at hp
      exact False.elim hp
    · fun_prop
    · exact (continuous_radialPush hR_pos.le).comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp
          (continuous_subtypeVal.comp continuous_snd)))
  have hfun_ball (p : I × U) : hfun p ∈ closedBall (0 : E) 1 := by
    dsimp [hfun]
    split_ifs with hp
    · exact mem_closedBall_zero_iff.2
        ((norm_lt_of_mem_ball_half (mem_ball_of_linear_to_center hδ_pos hp p.1)).le.trans hR_le)
    · exact mem_closedBall_zero_iff.2 (norm_radialPush_le_one p.1
        (mem_closedBall_zero_iff.1 p.2.val.property))
  have hfun_U (p : I × U) : ⟨hfun p, hfun_ball p⟩ ∈ U := by
    dsimp [hfun]
    split_ifs with hp
    · exact Or.inl (mem_ball_of_linear_to_center hδ_pos hp p.1)
    · have hRp : R < ‖(p.2.val : E)‖ := (p.2.property).resolve_left hp
      exact Or.inr (lt_norm_radialPush hR_pos hR_le hRp
        (mem_closedBall_zero_iff.1 p.2.val.property) p.1)
  have hfun_one_A (x : U) : ⟨hfun (1, x), hfun_ball (1, x)⟩ ∈ A := by
    dsimp [hfun]
    split_ifs with hx
    · refine Or.inl ?_
      change (1 - ((1 : I) : ℝ)) • (x.val : E) + ((1 : I) : ℝ) • y₀ = y₀
      simp
    · refine Or.inr ?_
      have hRx : R < ‖(x.val : E)‖ := (x.property).resolve_left hx
      rw [mem_sphere_zero_iff_norm]
      exact norm_radialPush_one hR_pos hRx.le
  let r : C(U, A) :=
    ⟨fun x ↦ ⟨⟨hfun (1, x), hfun_ball (1, x)⟩, hfun_one_A x⟩,
      ((hfun_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk _).subtype_mk _⟩
  let D : (ContinuousMap.id U).HomotopyRel ((ContinuousMap.inclusion hAU).comp r)
      {x : U | ↑x ∈ A} :=
    { toFun p := ⟨⟨hfun p, hfun_ball p⟩, hfun_U p⟩
      continuous_toFun := (hfun_cont.subtype_mk _).subtype_mk _
      map_zero_left x := by
        ext
        dsimp [hfun]
        split_ifs <;> simp [radialPush_zero]
      map_one_left x := rfl
      prop' t x hx := by
        ext
        rcases hx with hx | hx
        · have hx_eq : (x.val : E) = y₀ := hx
          have hball : (x.val : E) ∈ ball y₀ δ := hx_eq ▸ mem_ball_self hδ_pos
          change hfun (t, x) = (x.val : E)
          dsimp [hfun]
          rw [ite_eq_left hball, hx_eq, ← add_smul]
          simp
        · have hnorm : ‖(x.val : E)‖ = 1 := mem_sphere_zero_iff_norm.1 hx
          have hR_lt : R < ‖(x.val : E)‖ := by linarith
          have hnot : (x.val : E) ∉ ball y₀ δ := fun h ↦ (hU_split x).1 h hR_lt
          change hfun (t, x) = (x.val : E)
          dsimp [hfun]
          rw [ite_eq_right hnot]
          exact radialPush_of_norm_eq_one hR_pos hR_le t hnorm }
  let g (x : closedBall (0 : E) 1) : ℝ :=
    min (dist (x : E) y₀ / δ) ((1 - ‖(x : E)‖) / δ)
  have hg_nonneg (x : closedBall (0 : E) 1) : 0 ≤ g x :=
    le_min (div_nonneg dist_nonneg hδ_pos.le)
      (div_nonneg (sub_nonneg.2 (mem_closedBall_zero_iff.1 x.property)) hδ_pos.le)
  let f : C(closedBall (0 : E) 1, I) :=
    ⟨fun x ↦ projIcc 0 1 zero_le_one (g x), by fun_prop⟩
  have hf : ∀ x, f x = 0 ↔ x ∈ A := fun x ↦ by
    change projIcc 0 1 zero_le_one (g x) = 0 ↔ (x : E) = y₀ ∨ (x : E) ∈ sphere 0 1
    have hle0 : g x ≤ 0 ↔ g x = 0 := ⟨fun h ↦ le_antisymm h (hg_nonneg x), le_of_eq⟩
    rw [projIcc_eq_zero, hle0]
    have hmin : g x = 0 ↔ dist (x : E) y₀ / δ = 0 ∨ (1 - ‖(x : E)‖) / δ = 0 := by
      rcases le_total (dist (x : E) y₀ / δ) ((1 - ‖(x : E)‖) / δ) with h | h
      · simp only [g, min_eq_left h]
        exact ⟨fun h0 ↦ Or.inl h0, by
          rintro (h0 | h0)
          · exact h0
          · linarith [div_nonneg (dist_nonneg (x := (x : E)) (y := y₀)) hδ_pos.le]⟩
      · simp only [g, min_eq_right h]
        exact ⟨fun h0 ↦ Or.inr h0, by
          rintro (h0 | h0)
          · linarith [div_nonneg (sub_nonneg.2 (mem_closedBall_zero_iff.1 x.property)) hδ_pos.le]
          · exact h0⟩
    have hd1 : dist (x : E) y₀ / δ = 0 ↔ dist (x : E) y₀ = 0 :=
      div_eq_zero_iff.trans (or_iff_left hδ_pos.ne')
    have hd2 : (1 - ‖(x : E)‖) / δ = 0 ↔ 1 - ‖(x : E)‖ = 0 :=
      div_eq_zero_iff.trans (or_iff_left hδ_pos.ne')
    rw [hmin, hd1, hd2, dist_eq_zero, sub_eq_zero, mem_sphere_zero_iff_norm,
      eq_comm (a := (1 : ℝ))]
  have hfU : ∀ x, f x < 1 → x ∈ U := fun x hx ↦ by
    have hx_lt : g x < 1 := by
      by_contra hge
      exact hx.ne (projIcc_eq_one.2 (not_lt.1 hge))
    rcases min_lt_iff.1 hx_lt with h1 | h2
    · exact Or.inl (mem_ball.2 ((div_lt_one hδ_pos).1 h1))
    · have h2' : 1 - ‖(x : E)‖ < δ := (div_lt_one hδ_pos).1 h2
      exact Or.inr (by change R < ‖(x : E)‖; linarith)
  exact NDRPair.ofHomotopyRel hAU D f hf hfU

/-- For any interior point `y₀ ∈ ball (0 : E) 1` of a real normed vector space `E`, the union
`{y₀} ∪ sphere (0 : E) 1` has the homotopy extension property inside `closedBall (0 : E) 1`. -/
theorem hasHomotopyExtensionProperty_singleton_union_sphere_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) 1) :
    HasHomotopyExtensionProperty
      (Subtype.val ⁻¹' ({y₀} ∪ sphere (0 : E) 1) : Set (closedBall (0 : E) 1)) :=
  (NDRPair.singletonUnionSphereClosedBall hy₀).hasHomotopyExtensionProperty

/-- Every point `x₀ : X` of a Hausdorff space carrying a CW structure on `Set.univ` has the
homotopy extension property as a singleton `{x₀}` in `X`. -/
theorem hasHomotopyExtensionProperty_singleton_of_cwComplex_univ {X : Type u} [TopologicalSpace X]
    [T2Space X] [CWComplex (@univ X)] (x₀ : X) :
    HasHomotopyExtensionProperty ({x₀} : Set X) :=
  TauCeti.hasHomotopyExtensionProperty_singleton_of_cwComplex x₀

/-- Every singleton `{x₀}` in a Hausdorff CW complex `C` admits NDR data. -/
theorem nonempty_ndrPair_singleton_cwComplex {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (x₀ : C) :
    Nonempty (NDRPair ({x₀} : Set C)) :=
  nonempty_ndrPair_iff.2
    ⟨isClosed_singleton, TauCeti.hasHomotopyExtensionProperty_singleton (notMem_empty _)⟩

/-- Any closed singleton `{y₀}` having the homotopy extension property in a topological space `Y`
is a point of semilocal simple connectivity of `Y`. -/
theorem semilocallySimplyConnectedAt_of_hasHomotopyExtensionProperty_singleton {Y : Type*}
    [TopologicalSpace Y] {y₀ : Y} (hclosed : IsClosed ({y₀} : Set Y))
    (hhep : HasHomotopyExtensionProperty ({y₀} : Set Y)) :
    SemilocallySimplyConnectedAt y₀ := by
  obtain ⟨N⟩ := nonempty_ndrPair_iff.2 ⟨hclosed, hhep⟩
  refine semilocallySimplyConnectedAt_iff.2 ⟨{y : Y | N.control y < 1},
    isOpen_Iio.preimage N.control.continuous, ?_, fun γ hγ ↦ ?_⟩
  · change N.control y₀ < 1
    rw [(N.control_eq_zero_iff y₀).2 rfl]
    exact zero_lt_one
  · refine ⟨{ toFun p := N.deformation (p.1, γ p.2)
              continuous_toFun := N.deformation.continuous.comp
                (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
              map_zero_left t := N.deformation_zero (γ t)
              map_one_left t := by
                have ht : N.control (γ t) < 1 := hγ ⟨t, rfl⟩
                exact mem_singleton_iff.1 (N.deformation_one_mem ht)
              prop' s t ht := by
                rcases ht with rfl | ht
                · exact N.deformation_of_mem s (mem_singleton_iff.2 γ.source)
                · rw [mem_singleton_iff] at ht
                  subst ht
                  exact N.deformation_of_mem s (mem_singleton_iff.2 γ.target) }⟩

end PointHEP

/-! ### Part 4: Positive Infinite-Dimensional CW Witnesses and Negative Non-CW Contrast -/

section Witnesses

/-- Disjoint union of spheres $\coprod_{n \in \mathbb{N}} S^n$ inside
$\Sigma n : \mathbb{N},\, \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,(n + 1))$, an
infinite-dimensional Hausdorff CW complex. -/
@[expose] def infSphereUnion : Set (Σ n : ℕ, EuclideanSpace ℝ (Fin (n + 1))) :=
  univ.sigma fun n : ℕ ↦ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Definitional formula for `infSphereUnion`. -/
theorem infSphereUnion_def :
    infSphereUnion = univ.sigma fun n : ℕ ↦ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  rfl

/-- Classical CW structure on `infSphereUnion`, with one `0`-cell and one `n`-cell in each
summand `n : ℕ`. -/
@[instance_reducible]
def infSphereUnionCWComplex : CWComplex infSphereUnion :=
  let _ (n : ℕ) := sphereCWComplex (Fintype.card_fin (n + 1))
  Topology.CWComplex.sigma fun n : ℕ ↦ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- `infSphereUnion` is not finite-dimensional as a CW complex. -/
theorem not_finiteDimensional_infSphereUnion :
    let _ := infSphereUnionCWComplex
    ¬ RelCWComplex.FiniteDimensional infSphereUnion := by
  let _ (n : ℕ) := sphereCWComplex (Fintype.card_fin (n + 1))
  intro _ hfin
  have h := hfin.eventually_isEmpty_cell
  rw [Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  have hcard : Nat.card (cell (sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) N) ≠ 0 := by
    rw [nat_card_cell_sphereCWComplex (Fintype.card_fin (N + 1)) N]
    simp
  have hempty : IsEmpty (cell (sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) N) :=
    ⟨fun c ↦ (hN N le_rfl).false ((Topology.CWComplex.sigmaCellEquiv
      (fun n : ℕ ↦ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) N).symm ⟨N, c⟩)⟩
  exact hcard (Nat.card_eq_zero.2 (Or.inl hempty))

/-- Positive infinite-dimensional CW witness on `infSphereUnion`: it is Hausdorff, nontrivial,
infinite-dimensional as a CW complex, locally path-connected, semilocally simply connected, and
every singleton `{x₀}` has the homotopy extension property. -/
theorem infSphereUnion_witness :
    let _ := infSphereUnionCWComplex
    T2Space infSphereUnion ∧
      ¬ RelCWComplex.FiniteDimensional infSphereUnion ∧
      Nontrivial infSphereUnion ∧
      LocallyPathConnectedSpace infSphereUnion ∧
      SemilocallySimplyConnectedSpace infSphereUnion ∧
      (∀ x₀ : infSphereUnion, HasHomotopyExtensionProperty ({x₀} : Set infSphereUnion)) := by
  let := infSphereUnionCWComplex
  refine ⟨inferInstance, not_finiteDimensional_infSphereUnion, ?_, inferInstance,
    SemilocallySimplyConnectedSpace.of_cwComplex infSphereUnion,
    fun _ ↦ TauCeti.hasHomotopyExtensionProperty_singleton (notMem_empty _)⟩
  refine ⟨⟨⟨⟨0, WithLp.toLp 2 ![1]⟩, mem_univ _, by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp⟩,
    ⟨⟨0, WithLp.toLp 2 ![-1]⟩, mem_univ _, by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp⟩, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun p : infSphereUnion ↦ (p.val.2 0)) h
  norm_num at h0

/-- The disjoint union of all disks `TopCat.disk (k + 1)` indexed by `k : ℕ`, used to build
`infSphereWedge`. -/
abbrev infSphereDisks : Set (Σ k : ℕ, TopCat.disk.{0} (k + 1)) :=
  univ.sigma fun k : ℕ ↦ (univ : Set (TopCat.disk.{0} (k + 1)))

/-- Constant attaching maps sending every disk boundary `TopCat.diskBoundary (k + 1)` to
`PUnit.unit`. -/
@[expose] def infSphereAttaching : ∀ k : ℕ, C(TopCat.diskBoundary.{0} (k + 1), PUnit.{1}) :=
  fun _ ↦ ContinuousMap.const _ PUnit.unit

/-- Path-connected infinite wedge of spheres $\bigvee_{k \in \mathbb{N}} S^{k + 1}$, obtained by
attaching `(k + 1)`-disks to `PUnit` along constant boundary maps. -/
abbrev infSphereWedge : Type :=
  let _ := sigmaDiskRelCWComplex (fun k : ℕ ↦ k + 1)
  relCWAdjunctionSpace infSphereDisks (sigmaDiskAttachingMap infSphereAttaching)

/-- Hausdorff separation on `infSphereWedge`. -/
scoped instance instT2SpaceInfSphereWedge : T2Space infSphereWedge :=
  let _ := sigmaDiskRelCWComplex (fun k : ℕ ↦ k + 1)
  t2Space_relCWAdjunctionSpace (C := infSphereDisks) (sigmaDiskAttachingMap infSphereAttaching)

/-- The wedge basepoint of `infSphereWedge`. -/
@[expose] def infSphereWedgeBase : infSphereWedge :=
  let _ := sigmaDiskRelCWComplex (fun k : ℕ ↦ k + 1)
  pushout.inr (relCWBaseInclusion infSphereDisks)
    (TopCat.ofHom (sigmaDiskAttachingMap infSphereAttaching)) PUnit.unit

private theorem infSphereAttaching_mem_skeletonLT (k : ℕ)
    (x : TopCat.diskBoundary.{0} (k + 1)) :
    infSphereAttaching k x ∈
      (skeletonLT (univ : Set PUnit.{1}) ((k + 1 : ℕ) : ℕ∞) : Set PUnit.{1}) := by
  refine RelCWComplex.mem_skeletonLT_iff.2 (Or.inr ⟨0, by exact_mod_cast Nat.succ_pos k,
    ⟨PUnit.unit, mem_univ _⟩, ?_⟩)
  simp [openCell_zero_eq_singleton]

/-- Classical CW structure on `Set.univ` of `infSphereWedge`. -/
@[instance_reducible]
def infSphereWedgeCWComplex : CWComplex (univ : Set infSphereWedge) :=
  let _ := sigmaDiskRelCWComplex (fun k : ℕ ↦ k + 1)
  sigmaDiskAdjunctionCWComplex (fun k : ℕ ↦ k + 1) infSphereAttaching
    infSphereAttaching_mem_skeletonLT

/-- `infSphereWedge` is not finite-dimensional as a CW complex. -/
theorem not_finiteDimensional_infSphereWedge :
    let _ := infSphereWedgeCWComplex
    ¬ RelCWComplex.FiniteDimensional (univ : Set infSphereWedge) := by
  let := sigmaDiskRelCWComplex (fun k : ℕ ↦ k + 1)
  intro _ hfin
  have h := hfin.eventually_isEmpty_cell
  rw [Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  have hne : Nonempty (cell (univ : Set infSphereWedge) (N + 1)) :=
    ⟨(sigmaDiskAdjunctionCWComplexCellEquiv (fun k : ℕ ↦ k + 1)
      infSphereAttaching infSphereAttaching_mem_skeletonLT (N + 1)).symm (.inr ⟨N, rfl⟩)⟩
  exact (hN (N + 1) (Nat.le_succ N)).false (Classical.arbitrary _)

/-- `infSphereWedge` is path-connected. -/
theorem pathConnectedSpace_infSphereWedge : PathConnectedSpace infSphereWedge := by
  let := sigmaDiskRelCWComplex (fun k : ℕ ↦ k + 1)
  let := infSphereWedgeCWComplex
  refine ⟨⟨infSphereWedgeBase⟩, fun x y ↦ ?_⟩
  suffices hjoin : ∀ z : infSphereWedge, Joined infSphereWedgeBase z from
    (hjoin x).symm.trans (hjoin y)
  intro z
  have hz : z ∈ ⋃ (m : ℕ) (j : cell (univ : Set infSphereWedge) m),
      closedCell (C := (univ : Set infSphereWedge)) m j := by
    rw [CWComplex.union]
    exact mem_univ z
  obtain ⟨m, j, u, hu, rfl⟩ := by simpa [closedCell] using hz
  let e := sigmaDiskAdjunctionCWComplexCellEquiv (fun k : ℕ ↦ k + 1)
    infSphereAttaching infSphereAttaching_mem_skeletonLT m
  rcases h_eq : e j with h_inl | ⟨k, hk⟩
  · have hj_eq : j = e.symm (.inl h_inl) :=
      (e.symm_apply_apply j).symm.trans (congrArg e.symm h_eq)
    rw [hj_eq, sigmaDiskAdjunctionCWComplex_map_inl]
    exact Joined.refl infSphereWedgeBase
  · subst hk
    have hj_eq : j = e.symm (.inr ⟨k, rfl⟩) :=
      (e.symm_apply_apply j).symm.trans (congrArg e.symm h_eq)
    let p₁ : Fin (k + 1) → ℝ := Pi.single 0 1
    have hp₁_norm : ‖p₁‖ = 1 := by simp [p₁, Pi.norm_single]
    have hp₁_ball : p₁ ∈ closedBall (0 : Fin (k + 1) → ℝ) 1 :=
      mem_closedBall_zero_iff.2 hp₁_norm.le
    have hpc : PathConnectedSpace (closedBall (0 : Fin (k + 1) → ℝ) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 <|
        (convex_closedBall (0 : Fin (k + 1) → ℝ) 1).isPathConnected
          ⟨0, mem_closedBall_self zero_le_one⟩
    let γc := PathConnectedSpace.somePath
      (⟨p₁, hp₁_ball⟩ : closedBall (0 : Fin (k + 1) → ℝ) 1)
      ⟨u, mem_closedBall_zero_iff.2 hu⟩
    let γm := γc.map ((continuousOn (k + 1) j).domRestrict)
    have hstart : map (k + 1) j p₁ = infSphereWedgeBase := by
      rw [hj_eq, sigmaDiskAdjunctionCWComplex_map_inr (fun k : ℕ ↦ k + 1)
        infSphereAttaching infSphereAttaching_mem_skeletonLT k ⟨p₁, hp₁_ball⟩]
      let d₁ := (diskHomeomorphClosedBall (k + 1)).symm ⟨p₁, hp₁_ball⟩
      obtain ⟨s_bd, hs_bd⟩ := (norm_diskHomeomorphClosedBall_eq_one_iff d₁).1
        (by dsimp [d₁]; rw [Homeomorph.apply_symm_apply]; exact hp₁_norm)
      have hcond := ConcreteCategory.congr_hom (pushout.condition (f := relCWBaseInclusion
        infSphereDisks) (g := TopCat.ofHom (sigmaDiskAttachingMap infSphereAttaching)))
        ((sigmaDiskBoundaryHomeomorph (fun k : ℕ ↦ k + 1)).symm ⟨k, s_bd⟩)
      simp only [ConcreteCategory.comp_apply, TopCat.hom_ofHom,
        sigmaDiskAttachingMap_apply] at hcond
      have h1 : relCWBaseInclusion infSphereDisks
          ((sigmaDiskBoundaryHomeomorph (fun k : ℕ ↦ k + 1)).symm ⟨k, s_bd⟩) =
          ⟨⟨k, d₁⟩, mk_mem_sigma (mem_univ _) (mem_univ _)⟩ := by
        apply Subtype.ext
        change ((sigmaDiskBoundaryHomeomorph (fun k : ℕ ↦ k + 1)).symm ⟨k, s_bd⟩ :
          Σ i, TopCat.disk.{0} (i + 1)) = ⟨k, d₁⟩
        rw [coe_sigmaDiskBoundaryHomeomorph_symm_apply]
        exact Sigma.ext rfl (heq_of_eq hs_bd)
      exact (congrArg _ h1.symm).trans hcond
    exact ⟨γm.cast hstart.symm rfl⟩

/-- Positive path-connected infinite-dimensional CW witness on `infSphereWedge`: it is Hausdorff,
path-connected, nontrivial, infinite-dimensional as a CW complex, locally path-connected,
semilocally simply connected, admits its universal cover as a quotient covering map with a lifted
CW structure, and satisfies singleton HEP at every point. -/
theorem infSphereWedge_witness :
    let _ := infSphereWedgeCWComplex
    let _ := pathConnectedSpace_infSphereWedge
    T2Space infSphereWedge ∧
      PathConnectedSpace infSphereWedge ∧
      Nontrivial infSphereWedge ∧
      ¬ RelCWComplex.FiniteDimensional (univ : Set infSphereWedge) ∧
      LocallyPathConnectedSpace infSphereWedge ∧
      SemilocallySimplyConnectedSpace infSphereWedge ∧
      IsQuotientCoveringMap
        (UniversalCover.proj : UniversalCover infSphereWedgeBase → infSphereWedge)
        (FundamentalGroup infSphereWedge infSphereWedgeBase) ∧
      Nonempty (CWComplex (univ : Set (UniversalCover infSphereWedgeBase))) ∧
      (∀ x₀ : infSphereWedge, HasHomotopyExtensionProperty ({x₀} : Set infSphereWedge)) := by
  let := sigmaDiskRelCWComplex (fun k : ℕ ↦ k + 1)
  let := infSphereWedgeCWComplex
  let := pathConnectedSpace_infSphereWedge
  refine ⟨inferInstance, inferInstance, ?_, not_finiteDimensional_infSphereWedge, inferInstance,
    inferInstance, isQuotientCoveringMap_universalCover_of_cwComplex infSphereWedgeBase,
    ⟨cwComplexPreimageUniversalCover infSphereWedgeBase⟩,
    TauCeti.hasHomotopyExtensionProperty_singleton_of_cwComplex⟩
  let e := sigmaDiskAdjunctionCWComplexCellEquiv (fun k : ℕ ↦ k + 1)
    infSphereAttaching infSphereAttaching_mem_skeletonLT
  let c₀ := (e 0).symm (.inl ⟨PUnit.unit, mem_univ _⟩)
  let c₁ := (e 1).symm (.inr ⟨0, rfl⟩)
  refine ⟨⟨infSphereWedgeBase, map 1 c₁ 0, fun h ↦ ?_⟩⟩
  have h0 : infSphereWedgeBase ∈ openCell (C := (univ : Set infSphereWedge)) 0 c₀ := by
    refine ⟨0, mem_ball_self zero_lt_one, ?_⟩
    rw [sigmaDiskAdjunctionCWComplex_map_inl]
    rfl
  have h1 : map 1 c₁ 0 ∈ openCell (C := (univ : Set infSphereWedge)) 1 c₁ :=
    map_zero_mem_openCell 1 c₁
  exact (disjoint_openCell_of_ne (fun h' : (⟨0, c₀⟩ :
    Σ m, cell (univ : Set infSphereWedge) m) = ⟨1, c₁⟩ ↦ by cases h')).notMem_of_mem_left h0
      (h ▸ h1)

namespace HawaiianEarring

/-- The origin singleton `{0}` in `HawaiianEarring` does **not** have the homotopy extension
property. -/
theorem not_hasHomotopyExtensionProperty_singleton_zero :
    ¬ HasHomotopyExtensionProperty
        ({(0 : TauCeti.HawaiianEarring)} : Set TauCeti.HawaiianEarring) :=
  fun h ↦ TauCeti.HawaiianEarring.not_semilocallySimplyConnectedAt_zero
    (semilocallySimplyConnectedAt_of_hasHomotopyExtensionProperty_singleton isClosed_singleton h)

/-- `HawaiianEarring` does **not** have CW type (of any dimension). -/
theorem not_cwType : ¬ CWType TauCeti.HawaiianEarring :=
  fun h ↦ TauCeti.HawaiianEarring.not_semilocallySimplyConnectedSpace
    (SemilocallySimplyConnectedSpace.of_cwType h)

/-- `HawaiianEarring` carries **no** classical CW complex structure on `Set.univ` (of any
dimension). -/
theorem not_nonempty_cwComplex : ¬ Nonempty (CWComplex (univ : Set TauCeti.HawaiianEarring)) :=
  fun ⟨_⟩ ↦ not_cwType (CWType.of_cwComplex_univ TauCeti.HawaiianEarring)

/-- Negative non-CW contrast witness on `HawaiianEarring`: it is compact, metrizable,
path-connected, and locally path-connected, yet fails semilocal simple connectivity, fails
singleton HEP at the origin, has no CW structure on `Set.univ`, and does not have CW type. -/
theorem non_cw_contrast :
    CompactSpace TauCeti.HawaiianEarring ∧
      TopologicalSpace.MetrizableSpace TauCeti.HawaiianEarring ∧
      PathConnectedSpace TauCeti.HawaiianEarring ∧
      LocallyPathConnectedSpace TauCeti.HawaiianEarring ∧
      ¬ SemilocallySimplyConnectedSpace TauCeti.HawaiianEarring ∧
      ¬ HasHomotopyExtensionProperty
          ({(0 : TauCeti.HawaiianEarring)} : Set TauCeti.HawaiianEarring) ∧
      ¬ Nonempty (CWComplex (univ : Set TauCeti.HawaiianEarring)) ∧
      ¬ CWType TauCeti.HawaiianEarring :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    TauCeti.HawaiianEarring.not_semilocallySimplyConnectedSpace,
    not_hasHomotopyExtensionProperty_singleton_zero,
    not_nonempty_cwComplex, not_cwType⟩

end HawaiianEarring

end Witnesses

end Topology.CWComplex

end
