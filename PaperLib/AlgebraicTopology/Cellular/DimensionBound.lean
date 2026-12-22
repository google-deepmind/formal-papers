module

public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.CellAttachment
public import PaperLib.Topology.CWComplex.Connectedness
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import TauCeti.AlgebraicTopology.Cellular.Covering
public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TauCeti.AlgebraicTopology.Cellular.TopHomology
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Resolution
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.CWComplex.Classical.Product
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Basic
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Grassmannian
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Inclusion
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

import Mathlib.Algebra.Ring.ULift
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Singular
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.NotSimplyConnected
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic

/-!
# Cellular Dimension Bounds, Equivariant Cover Coinvariants, and Asphericity Obstructions

This module develops homology vanishing and top-degree freeness from cellular dimension bounds,
computes the coinvariant chain complex of a free cellular covering in terms of the base cellular
chains, and derives homological, cohomological, and torsion obstructions to asphericity and
finite-dimensional $K(G, 1)$ CW complexes.

## Main declarations

- **Dimension bounds & vanishing**: `Topology.RelCWComplex.isEmpty_cell_of_cellDim_lt`,
  `Topology.RelCWComplex.isEmpty_cell_of_cellDim_le`,
  `Topology.RelCWComplex.finiteDimensional_of_cellDim_lt`,
  `Topology.RelCWComplex.finiteDimensional_of_cellDim_le`, `AlgebraicTopology.cwComplexUniv`,
  `AlgebraicTopology.cellDim_cwComplexUniv`,
  `AlgebraicTopology.isZero_cellularHomology_of_isEmpty_cell`,
  `AlgebraicTopology.isZero_cellularHomology_of_cellDim_lt`,
  `AlgebraicTopology.isZero_singularHomology_complexBasePair_of_cellDim_lt`,
  `AlgebraicTopology.isZero_singularHomology_of_cellDim_lt`,
  `AlgebraicTopology.isZero_singularHomology_univ_of_cellDim_lt`,
  `AlgebraicTopology.isZero_singularHomology_of_homotopyEquiv_cellDim_lt`.
- **Top-degree freeness**: `AlgebraicTopology.free_cellularHomology_of_cellDim_le`,
  `AlgebraicTopology.free_singularHomology_complexBasePair_of_cellDim_le`,
  `AlgebraicTopology.free_singularHomology_of_cellDim_le`,
  `AlgebraicTopology.free_singularHomology_univ_of_cellDim_le`,
  `AlgebraicTopology.free_singularHomology_of_homotopyEquiv_cellDim_le`.
- **Cover coinvariants & group homology**:
  `AlgebraicTopology.cellularChainComplexRepCoinvariantsIso`,
  `AlgebraicTopology.coinvariantsTensorTrivialIso`,
  `AlgebraicTopology.coinvariantsTensorTrivialComplexIso`,
  `AlgebraicTopology.cellularChainComplexRepCoinvariantsTensorIso`,
  `AlgebraicTopology.cellularChainComplexRepCoinvariantsTensorTrivialIso`,
  `AlgebraicTopology.groupHomologyIsoCellularChainComplexRep`,
  `AlgebraicTopology.groupHomologyTrivialIsoCellularHomology`,
  `AlgebraicTopology.groupHomologyTrivialIsoSingularHomology`,
  `AlgebraicTopology.isZero_groupHomology_of_isEmpty_cell`,
  `AlgebraicTopology.isZero_groupCohomology_of_isEmpty_cell`,
  `AlgebraicTopology.isZero_groupHomology_of_cellDim_le`,
  `AlgebraicTopology.isZero_groupCohomology_of_cellDim_le`,
  `AlgebraicTopology.free_groupHomology_trivial_of_cellDim_le`,
  `AlgebraicTopology.isMulTorsionFree_of_contractible_covering_finiteDimensional`.
- **Asphericity obstructions & witnesses**:
  `AlgebraicTopology.IsAspherical.isMulTorsionFree_fundamentalGroup_of_finiteDimensional`,
  `AlgebraicTopology.IsAspherical.isZero_groupHomology_fundamentalGroup_of_isEmpty_cell`,
  `AlgebraicTopology.IsAspherical.isZero_groupCohomology_fundamentalGroup_of_isEmpty_cell`,
  `AlgebraicTopology.IsAspherical.free_groupHomology_fundamentalGroup_trivial_of_cellDim_le`,
  `AlgebraicTopology.IsEilenbergMacLaneSpaceOne.isMulTorsionFree`,
  `AlgebraicTopology.not_isAspherical_of_nontrivial_groupHomology_of_isEmpty_cell`,
  `AlgebraicTopology.not_isAspherical_of_nontrivial_groupCohomology_of_isEmpty_cell`,
  `AlgebraicTopology.not_isAspherical_of_not_isMulTorsionFree_of_finiteDimensional`,
  `AlgebraicTopology.not_isEilenbergMacLaneSpaceOne_of_not_isMulTorsionFree_of_finiteDimensional`,
  `AlgebraicTopology.circle_kZ1_witness`, `AlgebraicTopology.torus_kZ2_1_witness`,
  `AlgebraicTopology.presentationComplex_zmod2_not_isAspherical`,
  `AlgebraicTopology.realProjectiveSpace_two_not_isAspherical`,
  `AlgebraicTopology.not_isEilenbergMacLaneSpaceOne_zmod2_of_finiteDimensional`,
  `AlgebraicTopology.sphere_two_torsionFree_not_isAspherical`.

## References

* Jerzy Dydak, *Splitting of homotopy idempotents revisited*, arXiv:2408.02785 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.MonoidalCategory HomologicalComplex
open Limits Metric Module Representation Set Topology Topology.RelCWComplex
open scoped ContinuousMap MonoidAlgebra MonoidalCategory Topology.Homotopy

universe w v u

/-! ### Part 1: Cellular Dimension Bounds, Homology Vanishing, and Top-Degree Freeness -/

namespace Topology.RelCWComplex

variable {X : Type w} [TopologicalSpace X]

/-- If a relative CW complex `(C, D)` has `cellDim C < n`, then it has no cells in any dimension
`k ≥ n`. -/
theorem isEmpty_cell_of_cellDim_lt {C D : Set X} [RelCWComplex C D] {n k : ℕ}
    (h : cellDim C < ((n : ℕ∞) : WithBot ℕ∞)) (hk : n ≤ k) : IsEmpty (cell C k) := by
  refine not_nonempty_iff.mp fun hne ↦ ?_
  have hle : ((k : ℕ∞) : WithBot ℕ∞) ≤ cellDim C := le_cellDim_of_nonempty_cell hne
  have hnk : ((n : ℕ∞) : WithBot ℕ∞) ≤ ((k : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast hk
  exact h.not_ge (hnk.trans hle)

/-- If a relative CW complex `(C, D)` has `cellDim C ≤ d`, then it has no cells in any dimension
`k > d`. -/
theorem isEmpty_cell_of_cellDim_le {C D : Set X} [RelCWComplex C D] {d k : ℕ}
    (h : cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞)) (hk : d < k) : IsEmpty (cell C k) :=
  isEmpty_cell_of_cellDim_lt (lt_of_le_of_lt h (by exact_mod_cast Nat.lt_succ_self d)) hk

/-- A relative CW complex `(C, D)` with `cellDim C < n` is finite-dimensional. -/
theorem finiteDimensional_of_cellDim_lt {C D : Set X} [RelCWComplex C D] {n : ℕ}
    (h : cellDim C < ((n : ℕ∞) : WithBot ℕ∞)) : FiniteDimensional C :=
  cellDim_lt_top_iff_finiteDimensional.mp
    (h.trans (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n)))

/-- A relative CW complex `(C, D)` with `cellDim C ≤ d` is finite-dimensional. -/
theorem finiteDimensional_of_cellDim_le {C D : Set X} [RelCWComplex C D] {d : ℕ}
    (h : cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞)) : FiniteDimensional C :=
  cellDim_lt_top_iff_finiteDimensional.mp
    (h.trans_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top d)))

end Topology.RelCWComplex

namespace AlgebraicTopology

open TauCeti

section SubtypeCW

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

/-- Pull back an absolute CW structure on a closed Hausdorff subspace `C : Set X` to `univ : Set C`,
preserving the exact cell types `cell C n` in every dimension. -/
@[instance_reducible]
def cwComplexUniv : CWComplex (univ : Set C) := by
  classical
  have hne (n : ℕ) (i : cell C n) : C.Nonempty :=
    ⟨map n i 0, closedCell_subset_complex n i ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩
  let toSub (n : ℕ) (i : cell C n) : PartialEquiv (Fin n → ℝ) C :=
    { toFun x :=
        if hx : map n i x ∈ C then ⟨map n i x, hx⟩ else ⟨(hne n i).some, (hne n i).some_mem⟩
      invFun y := (map n i).symm y.val
      source := ball 0 1
      target := Subtype.val ⁻¹' (openCell n i)
      map_source' x hx := by
        have hmem : map n i x ∈ openCell n i := ⟨x, hx, rfl⟩
        have hC : map n i x ∈ C := openCell_subset_complex n i hmem
        simpa [hC] using hmem
      map_target' y hy := by
        rw [← source_eq (C := C) n i]
        exact (map n i).map_target (by simpa [openCell, ← source_eq (C := C) n i] using hy)
      left_inv' x hx := by
        have hC : map n i x ∈ C := openCell_subset_complex n i ⟨x, hx, rfl⟩
        simp only [hC, ↓reduceDIte]
        exact (map n i).left_inv (by rwa [source_eq])
      right_inv' y hy := by
        have hmem : y.val ∈ (map n i).target := by
          simpa [openCell, ← source_eq (C := C) n i] using hy
        exact Subtype.ext (by simp [(map n i).right_inv hmem]) }
  have hval (n : ℕ) (i : cell C n) (x : Fin n → ℝ) (hx : x ∈ closedBall 0 1) :
      (toSub n i x : X) = map n i x := by
    have hC : map n i x ∈ C := closedCell_subset_complex n i ⟨x, hx, rfl⟩
    simp [toSub, hC]
  have himg (n : ℕ) (i : cell C n) (s : Set (Fin n → ℝ)) (hs : s ⊆ closedBall 0 1) :
      Subtype.val '' (toSub n i '' s) = map n i '' s := by
    ext z
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hval n i x (hs hx)).symm⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨toSub n i x, ⟨x, hx, rfl⟩, hval n i x (hs hx)⟩⟩
  refine
    { cell := cell C
      map := toSub
      source_eq := fun _ _ ↦ rfl
      continuousOn := fun n i ↦
        continuousOn_iff_continuous_domRestrict.2 <| Continuous.subtype_mk
          ((continuousOn_iff_continuous_domRestrict.1
            (RelCWComplex.continuousOn (C := C) n i)).congr fun x ↦
              (hval n i x.val x.property).symm) _
      continuousOn_symm := fun n i ↦
        (RelCWComplex.continuousOn_symm (C := C) n i).comp continuous_subtypeVal.continuousOn
          fun y hy ↦ by simpa [toSub, openCell, ← source_eq (C := C) n i] using hy
      pairwiseDisjoint' := fun ⟨n, i⟩ _ ⟨m, j⟩ _ hne' ↦
        (disjoint_image_iff Subtype.val_injective).1 <| by
          rw [himg n i _ ball_subset_closedBall, himg m j _ ball_subset_closedBall]
          exact pairwiseDisjoint (C := C) (mem_univ _) (mem_univ _) hne'
      mapsTo' := fun n i ↦ by
        obtain ⟨I, hI⟩ := RelCWComplex.mapsTo (C := C) n i
        refine ⟨I, fun x hx ↦ ?_⟩
        have hmem : map n i x ∈ ⋃ (m : ℕ) (_ : m < n) (j ∈ I m), map m j '' closedBall 0 1 := by
          simpa only [empty_union] using hI hx
        simp only [mem_iUnion, exists_prop] at hmem ⊢
        obtain ⟨m, hmn, j, hj, y, hy, hyx⟩ := hmem
        exact ⟨m, hmn, j, hj, y, hy, Subtype.ext
          (by rw [hval m j y hy, hval n i x (sphere_subset_closedBall hx), hyx])⟩
      closed' := fun A _ hA ↦ by
        have hclosedE : IsClosed (Subtype.val '' A) := by
          refine (CWComplex.closed C (Subtype.val '' A)
            (by rintro _ ⟨y, -, rfl⟩; exact y.property)).2 fun n j ↦ ?_
          have heq : Subtype.val '' A ∩ closedCell n j =
              Subtype.val '' (A ∩ toSub n j '' closedBall 0 1) := by
            rw [image_inter Subtype.val_injective, himg n j _ Subset.rfl, closedCell]
          rw [heq]
          exact (CWComplex.isClosed (C := C)).isClosedEmbedding_subtypeVal.isClosedMap _ (hA n j)
        rw [← preimage_image_eq A Subtype.val_injective]
        exact hclosedE.preimage continuous_subtypeVal
      union' := eq_univ_of_forall fun y ↦ by
        have hyC : (y : X) ∈ ⋃ (n : ℕ) (j : cell C n), map n j '' closedBall 0 1 := by
          simpa only [closedCell] using (CWComplex.union (C := C)).symm.subset y.property
        obtain ⟨n, j, x, hx, hxy⟩ := by simpa only [mem_iUnion] using hyC
        exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨j, x, hx, Subtype.ext (by rw [hval n j x hx, hxy])⟩⟩ }

/-- The cellular dimension of `univ : Set C` under `AlgebraicTopology.cwComplexUniv` equals
`cellDim C`. -/
@[simp]
theorem cellDim_cwComplexUniv :
    let _ := cwComplexUniv C
    RelCWComplex.cellDim (univ : Set C) = RelCWComplex.cellDim C := by
  let _ := cwComplexUniv C
  simp only [RelCWComplex.cellDim_def]; rfl

end SubtypeCW

section HomologyVanishing

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- Cellular homology of a relative CW complex vanishes in any degree without relative `n`-cells,
with no finite-dimensionality or exact-colimit assumptions. -/
theorem isZero_cellularHomology_of_isEmpty_cell {A : Type u} [Category.{v} A] [HasCoproducts.{w} A]
    [Abelian A] (R : A) (n : ℕ) [IsEmpty (cell C n)] :
    IsZero ((cellularChainComplex C R).homology n) := by
  have hX : IsZero ((cellularChainComplex C R).X n) := by
    rw [cellularChainComplex_X]
    exact isZero_cellularChainGroup C n R
  exact (HomologicalComplex.ExactAt.of_isZero hX).isZero_homology

/-- Cellular homology of a relative CW complex vanishes in all degrees `k ≥ n` when
`cellDim C < n`. -/
theorem isZero_cellularHomology_of_cellDim_lt {A : Type u} [Category.{v} A] [HasCoproducts.{w} A]
    [Abelian A] (R : A) {n k : ℕ} (hdim : RelCWComplex.cellDim C < ((n : ℕ∞) : WithBot ℕ∞))
    (hk : n ≤ k) : IsZero ((cellularChainComplex C R).homology k) :=
  have := RelCWComplex.isEmpty_cell_of_cellDim_lt hdim hk
  isZero_cellularHomology_of_isEmpty_cell C R k

/-- Cellular homology of a relative CW complex vanishes in all degrees `k > d` when
`cellDim C ≤ d`. -/
theorem isZero_cellularHomology_of_cellDim_le {A : Type u} [Category.{v} A] [HasCoproducts.{w} A]
    [Abelian A] (R : A) {d k : ℕ} (hdim : RelCWComplex.cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞))
    (hk : d < k) : IsZero ((cellularChainComplex C R).homology k) :=
  have := RelCWComplex.isEmpty_cell_of_cellDim_le hdim hk
  isZero_cellularHomology_of_isEmpty_cell C R k

/-- Relative singular homology of an arbitrary (possibly infinite-dimensional) CW pair vanishes in
any degree without relative `n`-cells when sequential colimits and cell coproducts are exact. -/
theorem isZero_singularHomology_complexBasePair_of_isEmpty_cell_of_hasExactColimitsOfShape
    {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
    [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A] [HasColimitsOfShape ℕ A]
    [HasExactColimitsOfShape ℕ A] (R : A) (n : ℕ) [IsEmpty (cell C n)] :
    IsZero ((complexBasePair C).singularHomology R n) :=
  (isZero_cellularHomology_of_isEmpty_cell C R n).of_iso (cellularSingularHomologyIso C R n).symm

/-- Relative singular homology of `(C, D)` vanishes in all degrees `k ≥ n` when `cellDim C < n`. -/
theorem isZero_singularHomology_complexBasePair_of_cellDim_lt {A : Type u} [Category.{v} A]
    [HasCoproducts.{w} A] [Abelian A] [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A]
    (R : A) {n k : ℕ} (hdim : RelCWComplex.cellDim C < ((n : ℕ∞) : WithBot ℕ∞)) (hk : n ≤ k) :
    IsZero ((complexBasePair C).singularHomology R k) :=
  have := RelCWComplex.finiteDimensional_of_cellDim_lt hdim
  have := RelCWComplex.isEmpty_cell_of_cellDim_lt hdim hk
  isZero_singularHomology_complexBasePair_of_isEmpty_cell C R k

/-- Relative singular homology of `(C, D)` vanishes in all degrees `k > d` when `cellDim C ≤ d`. -/
theorem isZero_singularHomology_complexBasePair_of_cellDim_le {A : Type u} [Category.{v} A]
    [HasCoproducts.{w} A] [Abelian A] [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A]
    (R : A) {d k : ℕ} (hdim : RelCWComplex.cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞)) (hk : d < k) :
    IsZero ((complexBasePair C).singularHomology R k) :=
  have := RelCWComplex.finiteDimensional_of_cellDim_le hdim
  have := RelCWComplex.isEmpty_cell_of_cellDim_le hdim hk
  isZero_singularHomology_complexBasePair_of_isEmpty_cell C R k

section AbsoluteVanishing

variable (C : Set X) [CWComplex C]

/-- Ordinary singular homology of a Hausdorff CW complex `C` vanishes in any degree without
`n`-cells when sequential colimits and cell coproducts are exact. -/
theorem isZero_singularHomology_of_isEmpty_cell_of_hasExactColimitsOfShape {A : Type u}
    [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
    [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A] [HasColimitsOfShape ℕ A]
    [HasExactColimitsOfShape ℕ A] (R : A) (n : ℕ) [IsEmpty (cell C n)] :
    IsZero (((singularHomologyFunctor.{w} A n).obj R).obj (TopCat.of C)) :=
  (asIso ((complexBasePair C).singularHomologyπ R n)).isZero_iff.mpr
    (isZero_singularHomology_complexBasePair_of_isEmpty_cell_of_hasExactColimitsOfShape C R n)

/-- Ordinary singular homology of a Hausdorff CW complex `C` vanishes in all degrees `k ≥ n` when
`cellDim C < n`. -/
theorem isZero_singularHomology_of_cellDim_lt {A : Type u} [Category.{v} A] [HasCoproducts.{w} A]
    [Abelian A] [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A] (R : A) {n k : ℕ}
    (hdim : RelCWComplex.cellDim C < ((n : ℕ∞) : WithBot ℕ∞)) (hk : n ≤ k) :
    IsZero (((singularHomologyFunctor.{w} A k).obj R).obj (TopCat.of C)) :=
  (asIso ((complexBasePair C).singularHomologyπ R k)).isZero_iff.mpr
    (isZero_singularHomology_complexBasePair_of_cellDim_lt C R hdim hk)

/-- Ordinary singular homology of a Hausdorff CW complex `C` vanishes in all degrees `k > d` when
`cellDim C ≤ d`. -/
theorem isZero_singularHomology_of_cellDim_le {A : Type u} [Category.{v} A] [HasCoproducts.{w} A]
    [Abelian A] [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A] (R : A) {d k : ℕ}
    (hdim : RelCWComplex.cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞)) (hk : d < k) :
    IsZero (((singularHomologyFunctor.{w} A k).obj R).obj (TopCat.of C)) :=
  (asIso ((complexBasePair C).singularHomologyπ R k)).isZero_iff.mpr
    (isZero_singularHomology_complexBasePair_of_cellDim_le C R hdim hk)

/-- Ordinary singular homology of a Hausdorff space `X` carrying a CW structure on `Set.univ`
vanishes in all degrees `k ≥ n` when `cellDim (univ : Set X) < n`. -/
theorem isZero_singularHomology_univ_of_cellDim_lt [CWComplex (univ : Set X)] {A : Type u}
    [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
    [∀ m, HasExactColimitsOfShape (Discrete (cell (univ : Set X) m)) A] (R : A) {n k : ℕ}
    (hdim : RelCWComplex.cellDim (univ : Set X) < ((n : ℕ∞) : WithBot ℕ∞)) (hk : n ≤ k) :
    IsZero (((singularHomologyFunctor.{w} A k).obj R).obj (TopCat.of X)) :=
  (isZero_singularHomology_of_cellDim_lt (univ : Set X) R hdim hk).of_iso
    (((singularHomologyFunctor.{w} A k).obj R).mapIso
      (TopCat.isoOfHomeo (Homeomorph.Set.univ X)).symm)

/-- Ordinary singular homology of a Hausdorff space `X` carrying a CW structure on `Set.univ`
vanishes in all degrees `k > d` when `cellDim (univ : Set X) ≤ d`. -/
theorem isZero_singularHomology_univ_of_cellDim_le [CWComplex (univ : Set X)] {A : Type u}
    [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
    [∀ m, HasExactColimitsOfShape (Discrete (cell (univ : Set X) m)) A] (R : A) {d k : ℕ}
    (hdim : RelCWComplex.cellDim (univ : Set X) ≤ ((d : ℕ∞) : WithBot ℕ∞)) (hk : d < k) :
    IsZero (((singularHomologyFunctor.{w} A k).obj R).obj (TopCat.of X)) :=
  (isZero_singularHomology_of_cellDim_le (univ : Set X) R hdim hk).of_iso
    (((singularHomologyFunctor.{w} A k).obj R).mapIso
      (TopCat.isoOfHomeo (Homeomorph.Set.univ X)).symm)

/-- Singular homology of any space `Y` homotopy equivalent to a Hausdorff CW complex `C` vanishes
in all degrees `k ≥ n` when `cellDim C < n`. -/
theorem isZero_singularHomology_of_homotopyEquiv_cellDim_lt {Y : Type w} [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv Y C) {A : Type u} [Category.{v} A] [HasCoproducts.{w} A]
    [Abelian A] [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A] (R : A) {n k : ℕ}
    (hdim : RelCWComplex.cellDim C < ((n : ℕ∞) : WithBot ℕ∞)) (hk : n ≤ k) :
    IsZero (((singularHomologyFunctor.{w} A k).obj R).obj (TopCat.of Y)) :=
  (isZero_singularHomology_of_cellDim_lt C R hdim hk).of_iso (e.singularHomologyIso R k)

/-- Singular homology of any space `Y` homotopy equivalent to a Hausdorff CW complex `C` vanishes
in all degrees `k > d` when `cellDim C ≤ d`. -/
theorem isZero_singularHomology_of_homotopyEquiv_cellDim_le {Y : Type w} [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv Y C) {A : Type u} [Category.{v} A] [HasCoproducts.{w} A]
    [Abelian A] [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A] (R : A) {d k : ℕ}
    (hdim : RelCWComplex.cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞)) (hk : d < k) :
    IsZero (((singularHomologyFunctor.{w} A k).obj R).obj (TopCat.of Y)) :=
  (isZero_singularHomology_of_cellDim_le C R hdim hk).of_iso (e.singularHomologyIso R k)

end AbsoluteVanishing

end HomologyVanishing

section TopDegreeFreeness

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {k : Type w} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k] (M : ModuleCat.{w} k)
  [Module.Free k M]

/-- If a relative CW complex `(C, D)` satisfies `cellDim C ≤ d`, its cellular homology in degree `d`
with coefficients in a free module over a principal ideal ring without zero divisors is free. -/
theorem free_cellularHomology_of_cellDim_le {d : ℕ}
    (hdim : RelCWComplex.cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞)) :
    Module.Free k ((cellularChainComplex C M).homology d : ModuleCat k) :=
  have := RelCWComplex.isEmpty_cell_of_cellDim_le hdim (Nat.lt_succ_self d)
  free_cellularHomology_of_isEmpty_cell C M d

/-- If a relative CW complex `(C, D)` satisfies `cellDim C ≤ d`, its top relative singular homology
`H_d(C, D; M)` with coefficients in a free module over a principal ideal ring without zero divisors
is free. -/
theorem free_singularHomology_complexBasePair_of_cellDim_le {d : ℕ}
    (hdim : RelCWComplex.cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞)) :
    Module.Free k ((complexBasePair C).singularHomology M d : ModuleCat k) :=
  have := RelCWComplex.isEmpty_cell_of_cellDim_le hdim (Nat.lt_succ_self d)
  free_singularHomology_complexBasePair_of_isEmpty_cell C M d

end TopDegreeFreeness

section AbsoluteFreeness

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
  {k : Type w} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k] (M : ModuleCat.{w} k)
  [Module.Free k M]

/-- If an absolute Hausdorff CW complex `C` satisfies `cellDim C ≤ d`, its top singular homology
`H_d(C; M)` with coefficients in a free module over a principal ideal ring without zero divisors
is free. -/
theorem free_singularHomology_of_cellDim_le {d : ℕ}
    (hdim : RelCWComplex.cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞)) :
    Module.Free k (((singularHomologyFunctor.{w} (ModuleCat.{w} k) d).obj M).obj
      (TopCat.of C)) :=
  have := RelCWComplex.isEmpty_cell_of_cellDim_le hdim (Nat.lt_succ_self d)
  free_singularHomology_of_isEmpty_cell_succ C M d

/-- Any space `Y` homotopy equivalent to a Hausdorff CW complex `C` of cellular dimension at most
`d` has free top homology `H_d(Y; M)` over any principal ideal ring without zero divisors. -/
theorem free_singularHomology_of_homotopyEquiv_cellDim_le {Y : Type w}
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv Y C) {d : ℕ}
    (hdim : RelCWComplex.cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞)) :
    Module.Free k (((singularHomologyFunctor.{w} (ModuleCat.{w} k) d).obj M).obj
      (TopCat.of Y)) :=
  have := free_singularHomology_of_cellDim_le C M hdim
  .of_equiv (e.singularHomologyIso M d).symm.toLinearEquiv

end AbsoluteFreeness

section UnivFreeness

variable {X : Type w} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {k : Type w} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k] (M : ModuleCat.{w} k)
  [Module.Free k M]

/-- If a Hausdorff space `X` carries a CW structure on `Set.univ` with `cellDim (univ : Set X) ≤ d`,
then `H_d(X; M)` is free for any free module `M` over a PIR without zero divisors. -/
theorem free_singularHomology_univ_of_cellDim_le {d : ℕ}
    (hdim : RelCWComplex.cellDim (univ : Set X) ≤ ((d : ℕ∞) : WithBot ℕ∞)) :
    Module.Free k (((singularHomologyFunctor.{w} (ModuleCat.{w} k) d).obj M).obj
      (TopCat.of X)) := by
  have := free_singularHomology_of_cellDim_le (univ : Set X) M hdim
  have hiso :
      (((singularHomologyFunctor.{w} (ModuleCat.{w} k) d).obj M).obj
          (TopCat.of (univ : Set X))) ≅
        (((singularHomologyFunctor.{w} (ModuleCat.{w} k) d).obj M).obj (TopCat.of X)) :=
    ((singularHomologyFunctor.{w} (ModuleCat.{w} k) d).obj M).mapIso
      (TopCat.isoOfHomeo (Homeomorph.Set.univ X))
  exact .of_equiv hiso.toLinearEquiv

end UnivFreeness

/-! ### Part 2: Equivariant Cover Coinvariants and Group Homology Comparison -/

section CoverCoinvariants

variable {E B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  (C : Set B) {G : Type w} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G)
  [T2Space B] [CWComplex C] (R : Type w) [CommRing R]

private lemma coverRestrictPreimage_cellularChainBasis (n : ℕ)
    (c : let _ := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n) :
    let _ := cwComplexPreimage C hG.isCoveringMap
    have _ := hG.isCoveringMap.t2Space
    (cellularChainGroupMap (p ⁻¹' C) C (isCellular_restrictPreimage C hG.isCoveringMap)
        (ModuleCat.of R R) n).hom (cellularChainBasis (p ⁻¹' C) R n c) =
      cellularChainBasis C R n (cellPreimageEquiv C hG.isCoveringMap n c).1 := by
  let _ := cwComplexPreimage C hG.isCoveringMap
  have _ := hG.isCoveringMap.t2Space
  refine cellularChainGroupMap_cellularChainBasis (p ⁻¹' C) C
    (isCellular_restrictPreimage C hG.isCoveringMap) R fun x hx _ ↦ ?_
  have h1 := apply_map_cellPreimageEquiv_symm C hG.isCoveringMap
    (cellPreimageEquiv C hG.isCoveringMap n c) hx
  rw [Equiv.symm_apply_apply] at h1
  exact h1

private lemma coverRestrictPreimage_cellularChainGroupMap_invariant (n : ℕ) (g : G) :
    let _ := cwComplexPreimage C hG.isCoveringMap
    have _ := hG.isCoveringMap.t2Space
    (cellularChainGroupMap (p ⁻¹' C) C (isCellular_restrictPreimage C hG.isCoveringMap)
        (ModuleCat.of R R) n).hom ∘ₗ
        cellularChainRepresentation C hG R n g =
      (cellularChainGroupMap (p ⁻¹' C) C (isCellular_restrictPreimage C hG.isCoveringMap)
        (ModuleCat.of R R) n).hom := by
  let _ := cwComplexPreimage C hG.isCoveringMap
  have _ := hG.isCoveringMap.t2Space
  rw [cellularChainRepresentation_apply]
  refine (cellularChainBasis (p ⁻¹' C) R n).ext fun c ↦ ?_
  rw [LinearMap.comp_apply]
  have h1 :
      (cellularChainGroupMap _ _ (isCellular_preimageSMul C hG g) (ModuleCat.of R R) n).hom
          (cellularChainBasis (p ⁻¹' C) R n c) =
        cellularChainBasis (p ⁻¹' C) R n (let _ := cellPreimageMulAction C hG n; g • c) :=
    cellularChainGroupMap_cellularChainBasis _ _ _ R fun x _ _ ↦
      (coe_preimageSMul_apply C hG g _).trans (map_smul_cellPreimage C hG g c x).symm
  rw [h1, coverRestrictPreimage_cellularChainBasis C hG,
    coverRestrictPreimage_cellularChainBasis C hG, cellPreimageEquiv_smul_fst]

private def coverRestrictPreimageRepHom (n : ℕ) :
    Rep.of (cellularChainRepresentation C hG R n) ⟶
      Rep.trivial R G (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R) :=
  let _ := cwComplexPreimage C hG.isCoveringMap
  have _ := hG.isCoveringMap.t2Space
  Rep.ofHom
    { toLinearMap :=
        (cellularChainGroupMap (p ⁻¹' C) C (isCellular_restrictPreimage C hG.isCoveringMap)
          (ModuleCat.of R R) n).hom
      isIntertwining' g := by
        ext v
        simpa [Rep.trivial] using LinearMap.congr_fun
          (coverRestrictPreimage_cellularChainGroupMap_invariant C hG R n g) v }

private def cellularChainGroupCoinvariantsIso (n : ℕ) :
    (Rep.coinvariantsFunctor R G).obj (Rep.of (cellularChainRepresentation C hG R n)) ≅
      cellularChainGroup C (ModuleCat.of R R) n := by
  let _ := cwComplexPreimage C hG.isCoveringMap
  have _ := hG.isCoveringMap.t2Space
  let _ := cellPreimageMulAction C hG n
  choose s hs using fun i ↦
    exists_cellPreimageEquiv_fst_eq C hG.isCoveringMap hG.surjective (n := n) i
  let homLin : ((Rep.coinvariantsFunctor R G).obj
        (Rep.of (cellularChainRepresentation C hG R n)) : ModuleCat R) →ₗ[R]
      (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R) :=
    (Rep.desc (coverRestrictPreimageRepHom C hG R n)).hom
  let invLin : (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R) →ₗ[R]
      ((Rep.coinvariantsFunctor R G).obj
        (Rep.of (cellularChainRepresentation C hG R n)) : ModuleCat R) :=
    (cellularChainBasis C R n).constr R fun i ↦
      Coinvariants.mk (cellularChainRepresentation C hG R n)
        (cellularChainBasis (p ⁻¹' C) R n (s i))
  refine (LinearEquiv.ofLinearMap homLin invLin ?_ ?_).toModuleIso
  · refine (cellularChainBasis C R n).ext fun i ↦ ?_
    dsimp [homLin, invLin]
    rw [Module.Basis.constr_basis, Coinvariants.lift_mk]
    exact (coverRestrictPreimage_cellularChainBasis C hG R n (s i)).trans
      (congrArg (cellularChainBasis C R n) (hs i))
  · refine Coinvariants.hom_ext ((cellularChainBasis (p ⁻¹' C) R n).ext fun c ↦ ?_)
    dsimp [homLin, invLin]
    have hpush : (coverRestrictPreimageRepHom C hG R n).hom
        (cellularChainBasis (p ⁻¹' C) R n c) =
        cellularChainBasis C R n (cellPreimageEquiv C hG.isCoveringMap n c).1 :=
      coverRestrictPreimage_cellularChainBasis C hG R n c
    rw [hpush, Module.Basis.constr_basis]
    have hs' : (cellPreimageEquiv C hG.isCoveringMap n
        (s (cellPreimageEquiv C hG.isCoveringMap n c).1)).1 =
        (cellPreimageEquiv C hG.isCoveringMap n c).1 := hs _
    obtain ⟨g, hg⟩ := (exists_smul_eq_iff_cellPreimageEquiv_fst_eq C hG _ c).2 hs'
    have hmk : Coinvariants.mk (cellularChainRepresentation C hG R n)
          (cellularChainBasis (p ⁻¹' C) R n c) =
        Coinvariants.mk (cellularChainRepresentation C hG R n)
          (cellularChainBasis (p ⁻¹' C) R n
            (s (cellPreimageEquiv C hG.isCoveringMap n c).1)) := by
      conv_lhs =>
        rw [← hg, ← cellularChainRepresentation_cellularChainBasis C hG R g _,
          Coinvariants.mk_self_apply]
    exact hmk.symm

/-- **Coinvariant cellular chain isomorphism for a quotient covering map**: pushing cellular chains
forward along the covering projection `p : p ⁻¹' C → C` descends canonically (with no choice of
cell lifts) to an isomorphism of chain complexes
`((Rep.coinvariantsFunctor R G).mapHomologicalComplex _).obj (cellularChainComplexRep C hG R) ≅
cellularChainComplex C (ModuleCat.of R R)`. -/
def cellularChainComplexRepCoinvariantsIso :
    ((Rep.coinvariantsFunctor R G).mapHomologicalComplex _).obj (cellularChainComplexRep C hG R) ≅
      cellularChainComplex C (ModuleCat.of R R) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Rep.coinvariantsFunctor R G).mapIso (eqToIso (cellularChainComplexRep_X C hG R n)) ≪≫
      cellularChainGroupCoinvariantsIso C hG R n ≪≫
      eqToIso (cellularChainComplex_X C (ModuleCat.of R R) n).symm)
    fun i j hij ↦ by
      obtain rfl : j + 1 = i := hij
      let _ := cwComplexPreimage C hG.isCoveringMap
      have _ := hG.isCoveringMap.t2Space
      simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
        Functor.mapHomologicalComplex_obj_d, cellularChainComplexRep_d, Functor.map_comp,
        cellularChainComplex_d]
      refine (cancel_epi ((Rep.coinvariantsFunctor R G).map
        (eqToHom (cellularChainComplexRep_X C hG R (j + 1)).symm))).1 ?_
      apply Rep.coinvariantsFunctor_hom_ext
      apply ModuleCat.hom_ext
      refine (cellularChainBasis (p ⁻¹' C) R (j + 1)).ext fun c ↦ ?_
      have hcomm := congrArg
        (fun f : cellularChainGroup (p ⁻¹' C) (ModuleCat.of R R) (j + 1) ⟶
            cellularChainGroup C (ModuleCat.of R R) j ↦
          f.hom (cellularChainBasis (p ⁻¹' C) R (j + 1) c))
        (cellularChainGroupMap_comp_cellularDifferential (p ⁻¹' C) C
          (isCellular_restrictPreimage C hG.isCoveringMap) (ModuleCat.of R R) j)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
      have hdesc (m : ℕ) : (cellularChainGroupCoinvariantsIso C hG R m).hom =
          Rep.desc (coverRestrictPreimageRepHom C hG R m) :=
        ModuleCat.hom_ext rfl
      rw [hdesc (j + 1), hdesc j]
      calc _ = ((Rep.coinvariantsMk R G).app _ ≫
              ((Rep.coinvariantsFunctor R G).map
                (eqToHom (cellularChainComplexRep_X C hG R (j + 1)).symm) ≫
              (Rep.coinvariantsFunctor R G).map
                (eqToHom (cellularChainComplexRep_X C hG R (j + 1)))) ≫
              Rep.desc (coverRestrictPreimageRepHom C hG R (j + 1)) ≫
              (eqToHom (cellularChainComplex_X C (ModuleCat.of R R) (j + 1)).symm ≫
              eqToHom (cellularChainComplex_X C (ModuleCat.of R R) (j + 1))) ≫
              cellularDifferential C (ModuleCat.of R R) j ≫
              eqToHom (cellularChainComplex_X C (ModuleCat.of R R) j).symm).hom
                (cellularChainBasis (p ⁻¹' C) R (j + 1) c) := by
            simp only [Category.assoc]
        _ = eqToHom (cellularChainComplex_X C (ModuleCat.of R R) j).symm
              ((cellularDifferential C (ModuleCat.of R R) j).hom
                ((cellularChainGroupMap (p ⁻¹' C) C (isCellular_restrictPreimage C hG.isCoveringMap)
                  (ModuleCat.of R R) (j + 1)).hom
                    (cellularChainBasis (p ⁻¹' C) R (j + 1) c))) := by
            rw [← (Rep.coinvariantsFunctor R G).map_comp, eqToHom_trans, eqToHom_refl,
              CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl,
              Category.id_comp]
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Rep.coinvariantsMk_app_hom]
            congr 1
        _ = eqToHom (cellularChainComplex_X C (ModuleCat.of R R) j).symm
              ((cellularChainGroupMap (p ⁻¹' C) C (isCellular_restrictPreimage C hG.isCoveringMap)
                (ModuleCat.of R R) j).hom
                  ((cellularDifferential (p ⁻¹' C) (ModuleCat.of R R) j).hom
                    (cellularChainBasis (p ⁻¹' C) R (j + 1) c))) :=
            congrArg (eqToHom (cellularChainComplex_X C (ModuleCat.of R R) j).symm) hcomm
        _ = ((Rep.coinvariantsMk R G).app _ ≫
              ((Rep.coinvariantsFunctor R G).map
                (eqToHom (cellularChainComplexRep_X C hG R (j + 1)).symm) ≫
              (Rep.coinvariantsFunctor R G).map
                (eqToHom (cellularChainComplexRep_X C hG R (j + 1)))) ≫
              (Rep.coinvariantsFunctor R G).map (cellularDifferentialRep C hG R j) ≫
              ((Rep.coinvariantsFunctor R G).map
                (eqToHom (cellularChainComplexRep_X C hG R j).symm) ≫
              (Rep.coinvariantsFunctor R G).map
                (eqToHom (cellularChainComplexRep_X C hG R j))) ≫
              Rep.desc (coverRestrictPreimageRepHom C hG R j) ≫
              eqToHom (cellularChainComplex_X C (ModuleCat.of R R) j).symm).hom
                (cellularChainBasis (p ⁻¹' C) R (j + 1) c) := by
            rw [← (Rep.coinvariantsFunctor R G).map_comp, eqToHom_trans, eqToHom_refl,
              CategoryTheory.Functor.map_id, Category.id_comp,
              ← (Rep.coinvariantsFunctor R G).map_comp, eqToHom_trans, eqToHom_refl,
              CategoryTheory.Functor.map_id, Category.id_comp,
              ← (Rep.coinvariantsMk R G).naturality_assoc]
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Rep.coinvariantsMk_app_hom,
              Rep.forget₂_moduleCat_map, cellularDifferentialRep_hom_toLinearMap,
              ModuleCat.ofHom_hom]
            congr 1
        _ = _ := by
            simp only [Category.assoc]

end CoverCoinvariants

section TrivialTensorCoinvariants

open TensorProduct

variable {R G : Type w} [CommRing R] [Group G]

/-- Linear equivalence `(M ⊗[R] X)_G ≃ₗ[R] (X_G ⊗[R] M)` when `G` acts trivially on `M`. -/
private def coinvariantsTensorTrivialLinearEquiv (X : Rep.{w} R G) (M : ModuleCat.{w} R) :
    ((Rep.coinvariantsTensor R G).obj (Rep.trivial R G M)).obj X ≃ₗ[R]
      ((tensorRight M).obj ((Rep.coinvariantsFunctor R G).obj X) : ModuleCat R) := by
  let toFun : ((Rep.trivial R G M ⊗ X : Rep R G).ρ.Coinvariants) →ₗ[R]
      (X.ρ.Coinvariants ⊗[R] M) :=
    Coinvariants.lift ((Rep.trivial R G M).ρ.tprod X.ρ)
      (TensorProduct.lift
        { toFun := fun (m : M) ↦
            { toFun := fun (x : X) ↦ Coinvariants.mk X.ρ x ⊗ₜ[R] m
              map_add' := fun x y ↦ by rw [map_add, add_tmul]
              map_smul' := fun r x ↦ by rw [map_smul, smul_tmul', RingHom.id_apply] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun x ↦ by simp [tmul_add]
          map_smul' := fun r m ↦ LinearMap.ext fun x ↦ by
            change Coinvariants.mk X.ρ x ⊗ₜ[R] (r • m) = r • (Coinvariants.mk X.ρ x ⊗ₜ[R] m)
            rw [tmul_smul] })
      fun g ↦ TensorProduct.ext' fun m x ↦ by
        simp [Rep.trivial, Coinvariants.mk_self_apply]
  let invBase : X.ρ.Coinvariants →ₗ[R]
      (M →ₗ[R] (Rep.trivial R G M ⊗ X : Rep R G).ρ.Coinvariants) :=
    Coinvariants.lift X.ρ
      { toFun := fun (x : X) ↦
          { toFun := fun (m : M) ↦ Coinvariants.mk ((Rep.trivial R G M).ρ.tprod X.ρ) (m ⊗ₜ[R] x)
            map_add' := fun m₁ m₂ ↦ by rw [add_tmul, map_add]
            map_smul' := fun r m ↦ by
              calc Coinvariants.mk ((Rep.trivial R G M).ρ.tprod X.ρ) ((r • m) ⊗ₜ[R] x)
                  = Coinvariants.mk ((Rep.trivial R G M).ρ.tprod X.ρ) (r • (m ⊗ₜ[R] x)) := by
                    rw [← TensorProduct.smul_tmul']
                _ = r • Coinvariants.mk ((Rep.trivial R G M).ρ.tprod X.ρ) (m ⊗ₜ[R] x) :=
                    (Coinvariants.mk _).map_smul r _ }
        map_add' := fun x y ↦ LinearMap.ext fun m ↦ by dsimp; rw [tmul_add, map_add]
        map_smul' := fun r x ↦ LinearMap.ext fun m ↦ by
          calc Coinvariants.mk ((Rep.trivial R G M).ρ.tprod X.ρ) (m ⊗ₜ[R] (r • x))
              = Coinvariants.mk ((Rep.trivial R G M).ρ.tprod X.ρ) (r • (m ⊗ₜ[R] x)) := by
                rw [TensorProduct.tmul_smul]
            _ = r • Coinvariants.mk ((Rep.trivial R G M).ρ.tprod X.ρ) (m ⊗ₜ[R] x) :=
                (Coinvariants.mk _).map_smul r _ }
      fun g ↦ LinearMap.ext fun x ↦ LinearMap.ext fun m ↦ by
        simpa [Rep.trivial] using
          Coinvariants.mk_self_apply ((Rep.trivial R G M).ρ.tprod X.ρ) g (m ⊗ₜ[R] x)
  let invFun : (X.ρ.Coinvariants ⊗[R] M) →ₗ[R]
      (Rep.trivial R G M ⊗ X : Rep R G).ρ.Coinvariants :=
    TensorProduct.lift invBase
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply TensorProduct.ext'
    intro q m
    refine Coinvariants.induction_on q fun x ↦ ?_
    simp [toFun, invFun, invBase, TensorProduct.lift.tmul]
  · apply Coinvariants.hom_ext
    apply TensorProduct.ext'
    intro m x
    change invFun (toFun (Coinvariants.mk ((Rep.trivial R G M).ρ.tprod X.ρ) (m ⊗ₜ[R] x))) =
      Coinvariants.mk ((Rep.trivial R G M).ρ.tprod X.ρ) (m ⊗ₜ[R] x)
    simp [toFun, invFun, invBase, TensorProduct.lift.tmul]

/-- For a trivial coefficient module `M : ModuleCat R`, the tensor-coinvariant functor
`(M ⊗ -)_G` is canonically isomorphic to `(-)_G ⊗ M`. -/
def coinvariantsTensorTrivialIso (X : Rep.{w} R G) (M : ModuleCat.{w} R) :
    ((Rep.coinvariantsTensor R G).obj (Rep.trivial R G M)).obj X ≅
      (tensorRight M).obj ((Rep.coinvariantsFunctor R G).obj X) :=
  (coinvariantsTensorTrivialLinearEquiv X M).toModuleIso

/-- Evaluation of `AlgebraicTopology.coinvariantsTensorTrivialIso` on pure coinvariant tensors. -/
theorem coinvariantsTensorTrivialIso_hom_mk (X : Rep.{w} R G) (M : ModuleCat.{w} R)
    (m : M) (x : X) :
    (coinvariantsTensorTrivialIso X M).hom
        (Coinvariants.mk ((Rep.trivial R G M).ρ.tprod X.ρ) (m ⊗ₜ[R] x)) =
      Coinvariants.mk X.ρ x ⊗ₜ[R] m := by
  simp [coinvariantsTensorTrivialIso, coinvariantsTensorTrivialLinearEquiv]

/-- Naturality of `AlgebraicTopology.coinvariantsTensorTrivialIso` in the representation `X`. -/
def coinvariantsTensorTrivialNatIso (M : ModuleCat.{w} R) :
    (Rep.coinvariantsTensor R G).obj (Rep.trivial R G M) ≅
      Rep.coinvariantsFunctor R G ⋙ tensorRight M :=
  NatIso.ofComponents (fun X ↦ coinvariantsTensorTrivialIso X M) fun {X Y} φ ↦ by
    refine ModuleCat.hom_ext (Coinvariants.hom_ext (TensorProduct.ext' fun m x ↦ ?_))
    simp only [Functor.comp_obj, Functor.comp_map, ModuleCat.hom_comp, LinearMap.comp_apply]
    change (coinvariantsTensorTrivialIso Y M).hom
        (Coinvariants.mk ((Rep.trivial R G M).ρ.tprod Y.ρ) (m ⊗ₜ[R] φ.hom x)) =
      ((Rep.coinvariantsFunctor R G).map φ ▷ M).hom
        ((coinvariantsTensorTrivialIso X M).hom
          (Coinvariants.mk ((Rep.trivial R G M).ρ.tprod X.ρ) (m ⊗ₜ[R] x)))
    rw [coinvariantsTensorTrivialIso_hom_mk, coinvariantsTensorTrivialIso_hom_mk,
      ModuleCat.hom_whiskerRight, LinearMap.rTensor_tmul]; rfl

/-- Chain-complex version of `AlgebraicTopology.coinvariantsTensorTrivialNatIso`: for any chain
complex `K` in `Rep R G` and trivial `R`-module `M`, `K.coinvariantsTensorObj (Rep.trivial R G M)`
is canonically isomorphic to `((tensorRight M).mapHomologicalComplex _).obj` of the coinvariant
complex of `K`. -/
def coinvariantsTensorTrivialComplexIso (K : ChainComplex (Rep.{w} R G) ℕ) (M : ModuleCat.{w} R) :
    K.coinvariantsTensorObj (Rep.trivial R G M) ≅
      ((tensorRight M).mapHomologicalComplex _).obj
        (((Rep.coinvariantsFunctor R G).mapHomologicalComplex _).obj K) :=
  (NatIso.mapHomologicalComplex (coinvariantsTensorTrivialNatIso M) _).app K ≪≫
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun _ _ _ ↦ by simp

end TrivialTensorCoinvariants

section CoverGroupHomology

variable {E B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  (C : Set B) {G : Type w} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G)
  [T2Space B] [CWComplex C] (R : Type w) [CommRing R]

include hG

/-- For any `R`-module `M`, `(cellularChainComplexRep C hG R).coinvariantsTensorObj (Rep.trivial
R G M)` is canonically isomorphic to `((tensorRight M).mapHomologicalComplex _).obj
(cellularChainComplex C (ModuleCat.of R R))`. -/
def cellularChainComplexRepCoinvariantsTensorTrivialIso (M : ModuleCat.{w} R) :
    (cellularChainComplexRep C hG R).coinvariantsTensorObj (Rep.trivial R G M) ≅
      ((tensorRight M).mapHomologicalComplex _).obj
        (cellularChainComplex C (ModuleCat.of R R)) :=
  coinvariantsTensorTrivialComplexIso (cellularChainComplexRep C hG R) M ≪≫
    ((tensorRight M).mapHomologicalComplex _).mapIso
      (cellularChainComplexRepCoinvariantsIso C hG R)

/-- For the coefficient ring `R` with trivial `G`-action, the tensor-coinvariant cellular chain
complex `(cellularChainComplexRep C hG R).coinvariantsTensorObj (Rep.trivial R G R)` is
canonically isomorphic to `cellularChainComplex C (ModuleCat.of R R)`. -/
def cellularChainComplexRepCoinvariantsTensorIso :
    (cellularChainComplexRep C hG R).coinvariantsTensorObj (Rep.trivial R G R) ≅
      cellularChainComplex C (ModuleCat.of R R) :=
  cellularChainComplexRepCoinvariantsTensorTrivialIso C hG R (ModuleCat.of R R) ≪≫
    (NatIso.mapHomologicalComplex (MonoidalCategory.rightUnitorNatIso (ModuleCat.{w} R))
      (ComplexShape.down ℕ)).app (cellularChainComplex C (ModuleCat.of R R))

/-- When `p ⁻¹' C` is contractible, group homology `H_n(G, A)` of any `R[G]`-module `A` is
isomorphic to the `n`-th homology of `(cellularChainComplexRep C hG R).coinvariantsTensorObj A`. -/
def groupHomologyIsoCellularChainComplexRep [ContractibleSpace (p ⁻¹' C)]
    (A : Rep.{w} R G) (n : ℕ) :
    groupHomology A n ≅
      ((cellularChainComplexRep C hG R).coinvariantsTensorObj A).homology n :=
  let _ := Classical.decEq G
  groupHomologyIso A n (cellularResolution C hG R) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) n).mapIso
      (eqToIso (congrArg (HomologicalComplex.coinvariantsTensorObj A)
        (cellularResolution_complex C hG R)))

/-- When `p ⁻¹' C` is contractible, group homology `H_n(G, R)` with trivial coefficients in `R`
is isomorphic to the cellular homology `H_n^{\mathrm{cell}}(C; R)`. -/
def groupHomologyTrivialIsoCellularHomology [ContractibleSpace (p ⁻¹' C)] (n : ℕ) :
    groupHomology (Rep.trivial R G R) n ≅
      (cellularChainComplex C (ModuleCat.of R R)).homology n :=
  groupHomologyIsoCellularChainComplexRep C hG R (Rep.trivial R G R) n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) n).mapIso
      (cellularChainComplexRepCoinvariantsTensorIso C hG R)

/-- **Cellular-cover group-homology comparison**: when `p ⁻¹' C` is contractible,
`H_n(G, R) ≅ H_n(C; R)` in every degree `n`. -/
def groupHomologyTrivialIsoSingularHomology [ContractibleSpace (p ⁻¹' C)] (n : ℕ) :
    groupHomology (Rep.trivial R G R) n ≅
      ((singularHomologyFunctor.{w} (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of C) :=
  groupHomologyTrivialIsoCellularHomology C hG R n ≪≫
    cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of R R) n

private lemma isZero_cellularChainComplexRep_X (n : ℕ) [IsEmpty (cell C n)] :
    IsZero ((cellularChainComplexRep C hG R).X n) := by
  let _ := cwComplexPreimage C hG.isCoveringMap
  have _ := hG.isCoveringMap.t2Space
  have : IsEmpty (cell (p ⁻¹' C) n) :=
    (cellPreimageEquiv C hG.isCoveringMap n).isEmpty_congr.mpr inferInstance
  have hmod : IsZero (cellularChainGroup (p ⁻¹' C) (ModuleCat.of R R) n) :=
    isZero_cellularChainGroup _ n (ModuleCat.of R R)
  rw [cellularChainComplexRep_X, Rep.isZero_iff]
  exact ModuleCat.isZero_iff_subsingleton.mp hmod

/-- When `p ⁻¹' C` is contractible and `C` has no `n`-cells, group homology `H_n(G, A)` vanishes
for every representation `A : Rep R G`. -/
theorem isZero_groupHomology_of_isEmpty_cell [ContractibleSpace (p ⁻¹' C)]
    (n : ℕ) [IsEmpty (cell C n)] (A : Rep.{w} R G) : IsZero (groupHomology A n) := by
  have hterm : IsZero (((cellularChainComplexRep C hG R).coinvariantsTensorObj A).X n) :=
    ((Rep.coinvariantsTensor R G).obj A).map_isZero (isZero_cellularChainComplexRep_X C hG R n)
  exact (HomologicalComplex.ExactAt.of_isZero hterm).isZero_homology.of_iso
    (groupHomologyIsoCellularChainComplexRep C hG R A n)

/-- When `p ⁻¹' C` is contractible and `C` has no `n`-cells, group cohomology `H^n(G, A)` vanishes
for every representation `A : Rep R G`. -/
theorem isZero_groupCohomology_of_isEmpty_cell [ContractibleSpace (p ⁻¹' C)]
    (n : ℕ) [IsEmpty (cell C n)] (A : Rep.{w} R G) : IsZero (groupCohomology A n) := by
  have hrep := isZero_cellularChainComplexRep_X C hG R n
  have hterm : IsZero (((cellularChainComplexRep C hG R).linearYonedaObj R A).X n) :=
    ModuleCat.isZero_iff_subsingleton.mpr ⟨fun f g ↦ hrep.eq_of_src f g⟩
  have hiso : groupCohomology A n ≅
      ((cellularChainComplexRep C hG R).linearYonedaObj R A).homology n :=
    groupCohomologyIso A n (cellularResolution C hG R) ≪≫
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) n).mapIso
        (eqToIso (congrArg (fun K ↦ K.linearYonedaObj R A)
          (cellularResolution_complex C hG R)))
  exact (HomologicalComplex.ExactAt.of_isZero hterm).isZero_homology.of_iso hiso

/-- When `p ⁻¹' C` is contractible and `cellDim C ≤ d`, `H_n(G, A) = 0` for all `n > d` and
every `A : Rep R G`. -/
theorem isZero_groupHomology_of_cellDim_le [ContractibleSpace (p ⁻¹' C)] {d n : ℕ}
    (hdim : RelCWComplex.cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞)) (hn : d < n) (A : Rep.{w} R G) :
    IsZero (groupHomology A n) :=
  have := RelCWComplex.isEmpty_cell_of_cellDim_le hdim hn
  isZero_groupHomology_of_isEmpty_cell C hG R n A

/-- When `p ⁻¹' C` is contractible and `cellDim C ≤ d`, `H^n(G, A) = 0` for all `n > d` and
every `A : Rep R G` (so `cd_R(G) ≤ d`). -/
theorem isZero_groupCohomology_of_cellDim_le [ContractibleSpace (p ⁻¹' C)] {d n : ℕ}
    (hdim : RelCWComplex.cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞)) (hn : d < n) (A : Rep.{w} R G) :
    IsZero (groupCohomology A n) :=
  have := RelCWComplex.isEmpty_cell_of_cellDim_le hdim hn
  isZero_groupCohomology_of_isEmpty_cell C hG R n A

/-- When `p ⁻¹' C` is contractible and `C` has no `(d + 1)`-cells, over a principal ideal ring
without zero divisors `R`, the degree-`d` group homology `H_d(G, M)` with trivial coefficients in
any free `R`-module `M` is free. -/
theorem free_groupHomology_trivial_of_isEmpty_cell [ContractibleSpace (p ⁻¹' C)]
    [NoZeroDivisors R] [IsPrincipalIdealRing R]
    (M : ModuleCat.{w} R) [Module.Free R M] (d : ℕ) [IsEmpty (cell C (d + 1))] :
    Module.Free R (groupHomology (Rep.trivial R G M) d : ModuleCat R) := by
  let K : ChainComplex (ModuleCat.{w} R) ℕ :=
    ((tensorRight M).mapHomologicalComplex _).obj (cellularChainComplex C (ModuleCat.of R R))
  have hiso : groupHomology (Rep.trivial R G M) d ≅ K.homology d :=
    groupHomologyIsoCellularChainComplexRep C hG R (Rep.trivial R G M) d ≪≫
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) d).mapIso
        (cellularChainComplexRepCoinvariantsTensorTrivialIso C hG R M)
  have hzero : IsZero (K.X (d + 1)) := by
    have hX : IsZero ((cellularChainComplex C (ModuleCat.of R R)).X (d + 1)) := by
      rw [cellularChainComplex_X]
      exact isZero_cellularChainGroup C (d + 1) (ModuleCat.of R R)
    exact (tensorRight M).map_isZero hX
  have hd : K.d (d + 1) d = 0 := hzero.eq_of_src _ _
  have _ : Module.Free R (cellularChainGroup C (ModuleCat.of R R) d : ModuleCat R) :=
    Module.Free.of_basis (cellularChainBasis C R d)
  have _ : Module.Free R
      (TensorProduct R (cellularChainGroup C (ModuleCat.of R R) d : ModuleCat R) M) :=
    inferInstance
  have hfree_X : Module.Free R (K.X d : ModuleCat R) := .of_equiv
    (eqToIso (congrArg (· ⊗ M) (cellularChainComplex_X C (ModuleCat.of R R) d)) :
      (K.X d : ModuleCat R) ≅ ModuleCat.of R (TensorProduct R
        (cellularChainGroup C (ModuleCat.of R R) d : ModuleCat R) M)).symm.toLinearEquiv
  have hfree_hom : Module.Free R (K.homology d : ModuleCat R) :=
    .of_equiv (K.isoHomologyπ (d + 1) d (by simp) hd).toLinearEquiv
  exact .of_equiv hiso.symm.toLinearEquiv

/-- When `p ⁻¹' C` is contractible and `cellDim C ≤ d`, over a principal ideal ring without zero
divisors `R`, `H_d(G, M)` is free for every free `R`-module `M`. -/
theorem free_groupHomology_trivial_of_cellDim_le [ContractibleSpace (p ⁻¹' C)]
    [NoZeroDivisors R] [IsPrincipalIdealRing R] (M : ModuleCat.{w} R) [Module.Free R M] {d : ℕ}
    (hdim : RelCWComplex.cellDim C ≤ ((d : ℕ∞) : WithBot ℕ∞)) :
    Module.Free R (groupHomology (Rep.trivial R G M) d : ModuleCat R) :=
  have := RelCWComplex.isEmpty_cell_of_cellDim_le hdim (Nat.lt_succ_self d)
  free_groupHomology_trivial_of_isEmpty_cell C hG R M d

omit R in
/-- **Torsion-freeness of groups with a finite-dimensional contractible free CW cover**: if
`p : E → B` is a quotient covering map for `G` over a finite-dimensional Hausdorff CW complex `C`
such that `p ⁻¹' C` is contractible, then `G` is torsion-free (`IsMulTorsionFree G`), in any
universe. -/
theorem isMulTorsionFree_of_contractible_covering_finiteDimensional
    [RelCWComplex.FiniteDimensional C] [ContractibleSpace (p ⁻¹' C)] :
    IsMulTorsionFree G := by
  classical
  refine IsMulTorsionFree.of_not_isOfFinOrder fun g hg1 hgfin ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅))
  let n : ℕ := 2 * N + 1
  have hn_odd : Odd n := ⟨N, by omega⟩
  have hcell_empty : IsEmpty (cell C n) := hN n (by omega)
  let S : Subgroup G := Subgroup.zpowers g
  have hfinS : _root_.Finite S := hgfin.finite_zpowers
  have hcycS : IsCyclic S := Subgroup.isCyclic_zpowers g
  have hntS : Nontrivial S := ⟨⟨⟨g, Subgroup.mem_zpowers g⟩, 1, fun h ↦
    hg1 (congrArg Subtype.val h)⟩⟩
  have hcardS : 1 < Nat.card S := Finite.one_lt_card
  have _ : Fintype S := Fintype.ofFinite S
  let _ : CommGroup S := IsCyclic.commGroup
  obtain ⟨s₀, hs₀⟩ := IsCyclic.exists_generator (α := S)
  let T : Rep.{w} (ULift.{w} ℤ) S := Rep.trivial (ULift.{w} ℤ) S (ULift.{w} ℤ)
  have hzero : IsZero (groupHomology (Rep.ind S.subtype T) n) :=
    isZero_groupHomology_of_isEmpty_cell C hG (ULift.{w} ℤ) n (Rep.ind S.subtype T)
  have hiso : groupHomology (Rep.ind S.subtype T) n ≅ groupHomology T n :=
    groupHomology.indIso S T n
  have hsub_hom : Subsingleton (groupHomology T n) :=
    ModuleCat.isZero_iff_subsingleton.mp (hzero.of_iso hiso.symm)
  have heq :
      groupHomology T n ≃ₗ[ULift.{w} ℤ]
        QuotSMulTop (Nat.card S : ULift.{w} ℤ) (ULift.{w} ℤ) :=
    Rep.FiniteCyclicGroup.groupHomologyTrivialLinearEquivOdd (ULift.{w} ℤ) (ULift.{w} ℤ)
      s₀ hs₀ n hn_odd
  have hsub_quot : Subsingleton (QuotSMulTop (Nat.card S : ULift.{w} ℤ) (ULift.{w} ℤ)) :=
    heq.symm.toEquiv.subsingleton
  have h1 : (Submodule.Quotient.mk (1 : ULift.{w} ℤ) :
      QuotSMulTop (Nat.card S : ULift.{w} ℤ) (ULift.{w} ℤ)) = 0 :=
    hsub_quot.elim _ 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at h1
  obtain ⟨y, _, hy⟩ := h1
  have hy_int : (Nat.card S : ℤ) * y.down = 1 := by
    have := congrArg ULift.down hy
    simpa [smul_eq_mul] using this
  have hdvd : (Nat.card S : ℤ) ∣ 1 := ⟨y.down, hy_int.symm⟩
  have hle : (Nat.card S : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  omega

end CoverGroupHomology

/-! ### Part 3: Universal-Cover Specialization and Asphericity Obstructions -/

section UniversalCoverAspherical

private lemma isAspherical_universalCover_step {X : Type w} [TopologicalSpace X] [T2Space X]
    [CWComplex (@univ X)] [SemilocallySimplyConnectedSpace X] {x₀ : X} (hx : IsAspherical X x₀)
    {P : Prop}
    (h : ∀ [PathConnectedSpace X],
      IsQuotientCoveringMap (UniversalCover.proj : UniversalCover x₀ → X) (FundamentalGroup X x₀) →
      [ContractibleSpace ((UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ)] → P) : P := by
  have _ := hx.pathConnectedSpace
  have hG : IsQuotientCoveringMap (UniversalCover.proj : UniversalCover x₀ → X)
      (FundamentalGroup X x₀) := UniversalCover.isQuotientCoveringMap
  have _ := hG.isCoveringMap.contractibleSpace_preimage_univ_of_isAspherical hx
  exact h hG

namespace IsAspherical

variable {X : Type w} [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)] {x₀ : X}

/-- **Vanishing of `π₁(X)`-homology above cell-empty degrees**: if `X` is an aspherical
semilocally simply connected Hausdorff CW complex and has no `n`-cells, then
`H_n(π₁(X, x₀), A) = 0` for every commutative ring `R` and every `R[π₁(X, x₀)]`-module `A`. -/
theorem isZero_groupHomology_fundamentalGroup_of_isEmpty_cell
    [SemilocallySimplyConnectedSpace X] (hx : IsAspherical X x₀) (R : Type w) [CommRing R]
    (n : ℕ) [IsEmpty (cell (univ : Set X) n)] (A : Rep.{w} R (FundamentalGroup X x₀)) :
    IsZero (groupHomology A n) :=
  isAspherical_universalCover_step hx fun hG ↦
    isZero_groupHomology_of_isEmpty_cell (@univ X) hG R n A

/-- **Vanishing of `π₁(X)`-cohomology above cell-empty degrees**: if `X` is an aspherical
semilocally simply connected Hausdorff CW complex and has no `n`-cells, then
`H^n(π₁(X, x₀), A) = 0` for every commutative ring `R` and every `R[π₁(X, x₀)]`-module `A`. -/
theorem isZero_groupCohomology_fundamentalGroup_of_isEmpty_cell
    [SemilocallySimplyConnectedSpace X] (hx : IsAspherical X x₀) (R : Type w) [CommRing R]
    (n : ℕ) [IsEmpty (cell (univ : Set X) n)] (A : Rep.{w} R (FundamentalGroup X x₀)) :
    IsZero (groupCohomology A n) :=
  isAspherical_universalCover_step hx fun hG ↦
    isZero_groupCohomology_of_isEmpty_cell (@univ X) hG R n A

/-- **Homological dimension bound for aspherical CW complexes**: if `X` is aspherical and
`cellDim (univ : Set X) ≤ d`, then `H_n(π₁(X, x₀), A) = 0` for all `n > d` and every
`R[π₁(X, x₀)]`-module `A`. -/
theorem isZero_groupHomology_fundamentalGroup_of_cellDim_le (hx : IsAspherical X x₀)
    {d n : ℕ} (hdim : RelCWComplex.cellDim (univ : Set X) ≤ ((d : ℕ∞) : WithBot ℕ∞))
    (hn : d < n) (R : Type w) [CommRing R] (A : Rep.{w} R (FundamentalGroup X x₀)) :
    IsZero (groupHomology A n) := by
  have _ := RelCWComplex.finiteDimensional_of_cellDim_le hdim
  have _ := RelCWComplex.isEmpty_cell_of_cellDim_le hdim hn
  exact isZero_groupHomology_fundamentalGroup_of_isEmpty_cell hx R n A

/-- **Cohomological dimension bound for aspherical CW complexes**: if `X` is aspherical and
`cellDim (univ : Set X) ≤ d`, then `H^n(π₁(X, x₀), A) = 0` for all `n > d` and every
`R[π₁(X, x₀)]`-module `A`. -/
theorem isZero_groupCohomology_fundamentalGroup_of_cellDim_le (hx : IsAspherical X x₀)
    {d n : ℕ} (hdim : RelCWComplex.cellDim (univ : Set X) ≤ ((d : ℕ∞) : WithBot ℕ∞))
    (hn : d < n) (R : Type w) [CommRing R] (A : Rep.{w} R (FundamentalGroup X x₀)) :
    IsZero (groupCohomology A n) := by
  have _ := RelCWComplex.finiteDimensional_of_cellDim_le hdim
  have _ := RelCWComplex.isEmpty_cell_of_cellDim_le hdim hn
  exact isZero_groupCohomology_fundamentalGroup_of_isEmpty_cell hx R n A

/-- **Top-degree freeness of `π₁(X)`-homology**: if `X` is an aspherical Hausdorff CW complex
with `cellDim (univ : Set X) ≤ d`, then `H_d(π₁(X, x₀), M)` is free for every free module `M`
over a principal ideal ring without zero divisors. -/
theorem free_groupHomology_fundamentalGroup_trivial_of_cellDim_le (hx : IsAspherical X x₀)
    {d : ℕ} (hdim : RelCWComplex.cellDim (univ : Set X) ≤ ((d : ℕ∞) : WithBot ℕ∞))
    (R : Type w) [CommRing R] [NoZeroDivisors R] [IsPrincipalIdealRing R]
    (M : ModuleCat.{w} R) [Module.Free R M] :
    Module.Free R (groupHomology (Rep.trivial R (FundamentalGroup X x₀) M) d : ModuleCat R) := by
  have _ := RelCWComplex.finiteDimensional_of_cellDim_le hdim
  exact isAspherical_universalCover_step hx fun hG ↦
    free_groupHomology_trivial_of_cellDim_le (@univ X) hG R M hdim

/-- **Torsion-freeness of the fundamental group of a finite-dimensional aspherical CW complex**:
if `X` is a finite-dimensional Hausdorff CW complex and `IsAspherical X x₀`, then
`FundamentalGroup X x₀` is torsion-free (`IsMulTorsionFree`), in any universe. -/
theorem isMulTorsionFree_fundamentalGroup_of_finiteDimensional
    [RelCWComplex.FiniteDimensional (@univ X)] (hx : IsAspherical X x₀) :
    IsMulTorsionFree (FundamentalGroup X x₀) :=
  isAspherical_universalCover_step hx fun hG ↦
    isMulTorsionFree_of_contractible_covering_finiteDimensional (@univ X) hG

end IsAspherical

namespace IsEilenbergMacLaneSpaceOne

/-- **Every group admitting a finite-dimensional Hausdorff `K(G, 1)` CW complex is torsion-free**,
with `G` and `X` in arbitrary universes. -/
theorem isMulTorsionFree {G : Type v} [Group G] {X : Type w} [TopologicalSpace X] [T2Space X]
    [CWComplex (@univ X)] [RelCWComplex.FiniteDimensional (@univ X)] {x₀ : X}
    (hX : IsEilenbergMacLaneSpaceOne G X x₀) : IsMulTorsionFree G := by
  obtain ⟨e⟩ := hX.nonempty_fundamentalGroupMulEquiv
  have _ := IsAspherical.isMulTorsionFree_fundamentalGroup_of_finiteDimensional hX.isAspherical
  refine IsMulTorsionFree.of_not_isOfFinOrder fun g hg1 hgfin ↦ ?_
  have hg1' : e.symm g ≠ 1 := fun h ↦ hg1 (by simpa using congrArg e h)
  obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp hgfin
  exact hg1' (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨k, hk, by rw [← map_pow, hgk, map_one]⟩).eq_one'

/-- If `X` is a `K(G, 1)` CW complex of dimension `≤ d`, then `H_n(G, A) = 0` for all `n > d`
and every `A : Rep R G`. -/
theorem isZero_groupHomology_of_cellDim_le {G X : Type w} [Group G] [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] {x₀ : X} (hX : IsEilenbergMacLaneSpaceOne G X x₀)
    {d n : ℕ} (hdim : RelCWComplex.cellDim (univ : Set X) ≤ ((d : ℕ∞) : WithBot ℕ∞))
    (hn : d < n) (R : Type w) [CommRing R] (A : Rep.{w} R G) :
    IsZero (groupHomology A n) := by
  let _ := Classical.decEq (FundamentalGroup X x₀); let _ := Classical.decEq G
  obtain ⟨e⟩ := hX.nonempty_fundamentalGroupMulEquiv
  have hiso : groupHomology (Rep.res e.toMonoidHom A) n ≅ groupHomology A n :=
    groupHomology.mapIso e (LinearEquiv.refl R A.V) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) n
  exact (IsAspherical.isZero_groupHomology_fundamentalGroup_of_cellDim_le hX.isAspherical
    hdim hn R (Rep.res e.toMonoidHom A)).of_iso hiso.symm

/-- If `X` is a `K(G, 1)` CW complex of dimension `≤ d`, then `H^n(G, A) = 0` for all `n > d`
and every `A : Rep R G`. -/
theorem isZero_groupCohomology_of_cellDim_le {G X : Type w} [Group G] [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] {x₀ : X} (hX : IsEilenbergMacLaneSpaceOne G X x₀)
    {d n : ℕ} (hdim : RelCWComplex.cellDim (univ : Set X) ≤ ((d : ℕ∞) : WithBot ℕ∞))
    (hn : d < n) (R : Type w) [CommRing R] (A : Rep.{w} R G) :
    IsZero (groupCohomology A n) := by
  obtain ⟨e⟩ := hX.nonempty_fundamentalGroupMulEquiv
  have hiso : groupCohomology (Rep.res e.toMonoidHom A) n ≅ groupCohomology A n :=
    groupCohomology.mapIso e (LinearEquiv.refl R A.V) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) n
  exact (IsAspherical.isZero_groupCohomology_fundamentalGroup_of_cellDim_le hX.isAspherical
    hdim hn R (Rep.res e.toMonoidHom A)).of_iso hiso.symm

/-- If `X` is a `K(G, 1)` CW complex of dimension `≤ d`, then over a principal ideal ring without
zero divisors `R`, `H_d(G, M)` is free for every free `R`-module `M`. -/
theorem free_groupHomology_trivial_of_cellDim_le {G X : Type w} [Group G] [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] {x₀ : X} (hX : IsEilenbergMacLaneSpaceOne G X x₀)
    {d : ℕ} (hdim : RelCWComplex.cellDim (univ : Set X) ≤ ((d : ℕ∞) : WithBot ℕ∞))
    (R : Type w) [CommRing R] [NoZeroDivisors R] [IsPrincipalIdealRing R]
    (M : ModuleCat.{w} R) [Module.Free R M] :
    Module.Free R (groupHomology (Rep.trivial R G M) d : ModuleCat R) := by
  let _ := Classical.decEq (FundamentalGroup X x₀); let _ := Classical.decEq G
  obtain ⟨e⟩ := hX.nonempty_fundamentalGroupMulEquiv
  have hiso : groupHomology (Rep.trivial R (FundamentalGroup X x₀) M) d ≅
      groupHomology (Rep.trivial R G M) d :=
    groupHomology.mapIso e (LinearEquiv.refl R M) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) d
  have := IsAspherical.free_groupHomology_fundamentalGroup_trivial_of_cellDim_le hX.isAspherical
    hdim R M
  exact .of_equiv hiso.toLinearEquiv

/-- If `X` is a `K(G, 1)` CW complex, then `H_n(G, R) ≅ H_n(X; R)` for every commutative ring `R`
and degree `n`. -/
theorem nonempty_groupHomology_trivial_iso_singular {G X : Type w} [Group G] [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] [SemilocallySimplyConnectedSpace X] {x₀ : X}
    (hX : IsEilenbergMacLaneSpaceOne G X x₀) (R : Type w) [CommRing R] (n : ℕ) :
    Nonempty (groupHomology (Rep.trivial R G R) n ≅
      ((singularHomologyFunctor.{w} (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of X)) := by
  let _ := Classical.decEq (FundamentalGroup X x₀); let _ := Classical.decEq G
  have _ := hX.isAspherical.pathConnectedSpace
  obtain ⟨e⟩ := hX.nonempty_fundamentalGroupMulEquiv
  have hG : IsQuotientCoveringMap (UniversalCover.proj : UniversalCover x₀ → X)
      (FundamentalGroup X x₀) := UniversalCover.isQuotientCoveringMap
  have _ := hG.isCoveringMap.contractibleSpace_preimage_univ_of_isAspherical hX.isAspherical
  have hisoG : groupHomology (Rep.trivial R G R) n ≅
      groupHomology (Rep.trivial R (FundamentalGroup X x₀) R) n :=
    (groupHomology.mapIso e (LinearEquiv.refl R R) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) n).symm
  have hisoX :
      ((singularHomologyFunctor.{w} (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj
          (TopCat.of (univ : Set X)) ≅
        ((singularHomologyFunctor.{w} (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj
          (TopCat.of X) :=
    ((singularHomologyFunctor.{w} (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).mapIso
      (TopCat.isoOfHomeo (Homeomorph.Set.univ X))
  exact ⟨hisoG ≪≫ groupHomologyTrivialIsoSingularHomology (univ : Set X) hG R n ≪≫ hisoX⟩

end IsEilenbergMacLaneSpaceOne

section Obstructions

variable {X : Type w} [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)] {x₀ : X}

/-- **Homological obstruction to asphericity**: if `X` has no `n`-cells and some representation
`A` of `π₁(X, x₀)` has nontrivial group homology `H_n(π₁(X, x₀), A)`, then `X` is not
aspherical. -/
theorem not_isAspherical_of_nontrivial_groupHomology_of_isEmpty_cell
    [SemilocallySimplyConnectedSpace X] {R : Type w} [CommRing R]
    (n : ℕ) [IsEmpty (cell (univ : Set X) n)] (A : Rep.{w} R (FundamentalGroup X x₀))
    [Nontrivial (groupHomology A n)] : ¬ IsAspherical X x₀ := fun hx ↦
  not_subsingleton (groupHomology A n) (ModuleCat.isZero_iff_subsingleton.mp
    (IsAspherical.isZero_groupHomology_fundamentalGroup_of_isEmpty_cell hx R n A))

/-- **Cohomological obstruction to asphericity**: if `X` has no `n`-cells and some representation
`A` of `π₁(X, x₀)` has nontrivial group cohomology `H^n(π₁(X, x₀), A)`, then `X` is not
aspherical. -/
theorem not_isAspherical_of_nontrivial_groupCohomology_of_isEmpty_cell
    [SemilocallySimplyConnectedSpace X] {R : Type w} [CommRing R]
    (n : ℕ) [IsEmpty (cell (univ : Set X) n)] (A : Rep.{w} R (FundamentalGroup X x₀))
    [Nontrivial (groupCohomology A n)] : ¬ IsAspherical X x₀ := fun hx ↦
  not_subsingleton (groupCohomology A n) (ModuleCat.isZero_iff_subsingleton.mp
    (IsAspherical.isZero_groupCohomology_fundamentalGroup_of_isEmpty_cell hx R n A))

/-- **Torsion obstruction to asphericity**: a finite-dimensional Hausdorff CW complex whose
fundamental group has nontrivial torsion is not aspherical. -/
theorem not_isAspherical_of_not_isMulTorsionFree_of_finiteDimensional
    [RelCWComplex.FiniteDimensional (@univ X)]
    (htor : ¬ IsMulTorsionFree (FundamentalGroup X x₀)) : ¬ IsAspherical X x₀ := fun hx ↦
  htor (IsAspherical.isMulTorsionFree_fundamentalGroup_of_finiteDimensional hx)

/-- **Torsion obstruction to finite-dimensional `K(G, 1)` CW models**: if a group `G` has
nontrivial torsion, then no finite-dimensional Hausdorff CW complex in any universe can be a
`K(G, 1)`. -/
theorem not_isEilenbergMacLaneSpaceOne_of_not_isMulTorsionFree_of_finiteDimensional
    {G : Type v} [Group G] (htor : ¬ IsMulTorsionFree G)
    [RelCWComplex.FiniteDimensional (@univ X)] :
    ¬ IsEilenbergMacLaneSpaceOne G X x₀ := fun hX ↦
  htor (IsEilenbergMacLaneSpaceOne.isMulTorsionFree hX)

end Obstructions

end UniversalCoverAspherical

/-! ### Part 4: Domain-Authentic Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses

/-- **Positive `1`-dimensional `K(ℤ, 1)` witness (`S¹`)**: the unit circle `S¹ ⊆ ℝ²` carries a
`1`-dimensional CW structure (`cellDim = 1`) and is a `K(Multiplicative ℤ, 1)` space; consequently
`H_n(Multiplicative ℤ, A) = 0` and `H^n(Multiplicative ℤ, A) = 0` for all `n ≥ 2`, while
`H_1(Multiplicative ℤ, ℤ)` is nontrivial and free abelian. -/
theorem circle_kZ1_witness :
    let _ := sphereCWComplex (Fintype.card_fin 2)
    let _ := cwComplexUniv (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    Nontrivial Sphere1 ∧
      RelCWComplex.cellDim (univ : Set Sphere1) = (1 : ℕ∞) ∧
      IsEilenbergMacLaneSpaceOne (Multiplicative ℤ) Sphere1 Sphere1.east ∧
      (∀ (n : ℕ), 1 < n → ∀ (A : Rep.{0} ℤ (Multiplicative ℤ)),
        IsZero (groupHomology A n) ∧ IsZero (groupCohomology A n)) ∧
      (Module.Free ℤ (groupHomology (Rep.trivial ℤ (Multiplicative ℤ) (ModuleCat.of ℤ ℤ)) 1 :
        ModuleCat ℤ) ∧
       Nontrivial (groupHomology (Rep.trivial ℤ (Multiplicative ℤ) (ModuleCat.of ℤ ℤ)) 1)) := by
  let _ := sphereCWComplex (Fintype.card_fin 2)
  let _ := cwComplexUniv (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hnt : Nontrivial Sphere1 := ⟨⟨Sphere1.east, -Sphere1.east, fun h ↦ by
    have h0 : (Sphere1.east : EuclideanSpace ℝ (Fin 2)) 0 =
        -(Sphere1.east : EuclideanSpace ℝ (Fin 2)) 0 :=
      congrArg (fun x : Sphere1 ↦ (x : EuclideanSpace ℝ (Fin 2)) 0) h
    have hval : (1 : ℝ) = -1 := by simpa [Sphere1.coe_east] using h0
    norm_num at hval⟩⟩
  have hdim : RelCWComplex.cellDim (univ : Set Sphere1) = (1 : ℕ∞) := by
    rw [cellDim_cwComplexUniv, CWComplex.cellDim_sphere (Fintype.card_fin 2)]; rfl
  have he : Sphere1 ≃ₜ AddCircle (1 : ℝ) :=
    EuclideanSpace.sphereHomeomorphCircle.trans (AddCircle.homeomorphCircle one_ne_zero).symm
  have hK : IsEilenbergMacLaneSpaceOne (Multiplicative ℤ) Sphere1 Sphere1.east :=
    (AddCircle.isEilenbergMacLaneSpaceOne 1 one_ne_zero 0).of_homotopyEquiv
      he.symm.toHomotopyEquiv Sphere1.east
  have hvan : ∀ (n : ℕ), 1 < n → ∀ (A : Rep.{0} ℤ (Multiplicative ℤ)),
      IsZero (groupHomology A n) ∧ IsZero (groupCohomology A n) := fun n hn A ↦
    ⟨IsEilenbergMacLaneSpaceOne.isZero_groupHomology_of_cellDim_le hK hdim.le hn ℤ A,
     IsEilenbergMacLaneSpaceOne.isZero_groupCohomology_of_cellDim_le hK hdim.le hn ℤ A⟩
  have hfree : Module.Free ℤ
      (groupHomology (Rep.trivial ℤ (Multiplicative ℤ) (ModuleCat.of ℤ ℤ)) 1 : ModuleCat ℤ) :=
    IsEilenbergMacLaneSpaceOne.free_groupHomology_trivial_of_cellDim_le hK hdim.le ℤ
      (ModuleCat.of ℤ ℤ)
  have _ := RelCWComplex.finiteDimensional_of_cellDim_le hdim.le
  obtain ⟨hiso⟩ := IsEilenbergMacLaneSpaceOne.nonempty_groupHomology_trivial_iso_singular hK ℤ 1
  have hrank : Module.finrank ℤ
      (groupHomology (Rep.trivial ℤ (Multiplicative ℤ) (ModuleCat.of ℤ ℤ)) 1 : ModuleCat ℤ) =
      1 := by
    rw [hiso.toLinearEquiv.finrank_eq]
    simpa using ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
      (k := ℤ) (ModuleCat.of ℤ ℤ) (E := EuclideanSpace ℝ (Fin 2))
      (d := 1) (finrank_euclideanSpace_fin (n := 2)) 1
  have hnt_hom : Nontrivial
      (groupHomology (Rep.trivial ℤ (Multiplicative ℤ) (ModuleCat.of ℤ ℤ)) 1) := by
    by_contra hsub
    have _ : Subsingleton
        (groupHomology (Rep.trivial ℤ (Multiplicative ℤ) (ModuleCat.of ℤ ℤ)) 1) :=
      not_nontrivial_iff_subsingleton.mp hsub
    rw [Module.finrank_zero_of_subsingleton] at hrank; exact zero_ne_one hrank
  exact ⟨hnt, hdim, hK, hvan, hfree, hnt_hom⟩

/-- **Positive `2`-dimensional `K(ℤ², 1)` witness (`T² = S¹ × S¹`)**: the `2`-torus carries a
`2`-dimensional CW structure (`cellDim = 2`) and is a `K(Multiplicative ℤ × Multiplicative ℤ, 1)`
space; consequently `H_n(ℤ², A) = 0` and `H^n(ℤ², A) = 0` for all `n ≥ 3`, and `H_2(ℤ², ℤ)` is
free abelian. -/
theorem torus_kZ2_1_witness :
    let _ := sphereCWComplex (Fintype.card_fin 2)
    let _ := finite_sphereCWComplex (Fintype.card_fin 2)
    let T2Set : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let _ := cwComplexUniv T2Set
    Nontrivial T2Set ∧
      RelCWComplex.cellDim (univ : Set T2Set) = (2 : ℕ∞) ∧
      (∃ t₀ : T2Set,
        IsEilenbergMacLaneSpaceOne (Multiplicative ℤ × Multiplicative ℤ) T2Set t₀) ∧
      (∀ (n : ℕ), 2 < n → ∀ (A : Rep.{0} ℤ (Multiplicative ℤ × Multiplicative ℤ)),
        IsZero (groupHomology A n) ∧ IsZero (groupCohomology A n)) ∧
      Module.Free ℤ
        (groupHomology (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ)
          (ModuleCat.of ℤ ℤ)) 2 : ModuleCat ℤ) := by
  let _ := sphereCWComplex (Fintype.card_fin 2)
  let _ := finite_sphereCWComplex (Fintype.card_fin 2)
  let T2Set : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let _ := cwComplexUniv T2Set
  let t₀ : T2Set :=
      ⟨(Sphere1.east.val, Sphere1.east.val), Sphere1.east.property, Sphere1.east.property⟩
  let t₁ : T2Set :=
      ⟨(-Sphere1.east.val, Sphere1.east.val), (-Sphere1.east).property, Sphere1.east.property⟩
  have hnt : Nontrivial T2Set := ⟨⟨t₀, t₁, fun h ↦ by
    have h0 := congrArg (fun x : T2Set ↦ x.val.1 0) h
    have hval : (1 : ℝ) = -1 := by simpa [t₀, t₁, Sphere1.coe_east] using h0
    norm_num at hval⟩⟩
  have hdim : RelCWComplex.cellDim (univ : Set T2Set) = (2 : ℕ∞) := by
    rw [cellDim_cwComplexUniv, CWComplex.cellDim_prod,
      CWComplex.cellDim_sphere (Fintype.card_fin 2)]; norm_num
  have heS1 : Sphere1 ≃ₜ AddCircle (1 : ℝ) :=
    EuclideanSpace.sphereHomeomorphCircle.trans (AddCircle.homeomorphCircle one_ne_zero).symm
  have heT2 : T2Set ≃ₜ AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    (Homeomorph.Set.prod _ _).trans (heS1.prodCongr heS1)
  have hAdd : IsEilenbergMacLaneSpaceOne (Multiplicative ℤ × Multiplicative ℤ)
      (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) (0, 0) :=
    (AddCircle.isEilenbergMacLaneSpaceOne 1 one_ne_zero 0).prod
      (AddCircle.isEilenbergMacLaneSpaceOne 1 one_ne_zero 0)
  have hK : IsEilenbergMacLaneSpaceOne (Multiplicative ℤ × Multiplicative ℤ) T2Set t₀ :=
    hAdd.of_homotopyEquiv heT2.symm.toHomotopyEquiv t₀
  have hvan : ∀ (n : ℕ), 2 < n → ∀ (A : Rep.{0} ℤ (Multiplicative ℤ × Multiplicative ℤ)),
      IsZero (groupHomology A n) ∧ IsZero (groupCohomology A n) := fun n hn A ↦
    ⟨IsEilenbergMacLaneSpaceOne.isZero_groupHomology_of_cellDim_le hK hdim.le hn ℤ A,
     IsEilenbergMacLaneSpaceOne.isZero_groupCohomology_of_cellDim_le hK hdim.le hn ℤ A⟩
  have hfree : Module.Free ℤ
      (groupHomology (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ)
        (ModuleCat.of ℤ ℤ)) 2 : ModuleCat ℤ) :=
    IsEilenbergMacLaneSpaceOne.free_groupHomology_trivial_of_cellDim_le hK hdim.le ℤ
      (ModuleCat.of ℤ ℤ)
  exact ⟨hnt, hdim, ⟨t₀, hK⟩, hvan, hfree⟩

/-- **Negative `2`-complex torsion witness (`PresentationComplex {a²}`)**: the presentation
complex of `⟨a | a² = 1⟩` has `cellDim ≤ 2` and nontrivial order-`2` fundamental group, so it is
not aspherical. -/
theorem presentationComplex_zmod2_not_isAspherical :
    let R : Set (FreeGroup Unit) := {FreeGroup.of () ^ 2}
    Nontrivial (PresentationComplex R) ∧
      RelCWComplex.cellDim (univ : Set (PresentationComplex R)) ≤ (2 : ℕ∞) ∧
      ¬ IsAspherical (PresentationComplex R) (PresentationComplex.basepoint R) := by
  let R : Set (FreeGroup Unit) := {FreeGroup.of () ^ 2}
  have hw := PresentationComplex.nontrivial_zmod2_witness
  have hdim : RelCWComplex.cellDim (univ : Set (PresentationComplex R)) ≤ (2 : ℕ∞) := by
    rw [RelCWComplex.cellDim_le_iff]
    intro m ⟨c⟩
    by_contra! hm
    have hgt : 3 ≤ m := by
      have : (2 : ℕ∞) < (m : ℕ∞) := by exact_mod_cast hm
      have : 2 < m := by exact_mod_cast this
      omega
    exact (PresentationComplex.isEmpty_cell R hgt).false c
  have hne_pres : (PresentedGroup.of (rels := R) () : PresentedGroup R) ≠ 1 := by
    intro h
    let φ : PresentedGroup R →* Multiplicative (ZMod 2) :=
      PresentedGroup.toGroup (f := fun _ : Unit ↦ Multiplicative.ofAdd (1 : ZMod 2)) fun r hr ↦ by
        obtain rfl : r = FreeGroup.of () ^ 2 := mem_singleton_iff.mp hr
        simp only [map_pow, FreeGroup.lift_apply_of]
        change Multiplicative.ofAdd ((1 : ZMod 2) + (1 : ZMod 2) + 0) = Multiplicative.ofAdd 0
        decide
    have hφ := congrArg φ h
    simp only [φ, PresentedGroup.toGroup.of, map_one] at hφ
    exact one_ne_zero (Multiplicative.ofAdd.injective hφ)
  have hpow : (PresentedGroup.of (rels := R) () : PresentedGroup R) ^ 2 = 1 :=
    PresentedGroup.one_of_mem (mem_singleton (FreeGroup.of () ^ 2))
  let e := (PresentationComplex.fundamentalGroupMulEquiv R).symm
  have htor : ¬ IsMulTorsionFree
      (FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R)) := by
    intro htf
    have hfin : IsOfFinOrder (e (PresentedGroup.of (rels := R) ())) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by rw [← map_pow, hpow, map_one]⟩
    exact hne_pres (e.injective (hfin.eq_one'.trans (map_one e).symm))
  exact ⟨hw.1, hdim, not_isAspherical_of_not_isMulTorsionFree_of_finiteDimensional htor⟩

/-- **Negative `2`-dimensional manifold witness (`ℝP²`)**: the `2`-dimensional real projective
plane has `cellDim = 2` and fundamental group `ℤˣ`, so the CW torsion obstruction proves
`¬ IsAspherical (RealProjectiveSpace 2) x₀`. -/
theorem realProjectiveSpace_two_not_isAspherical (x₀ : RealProjectiveSpace 2) :
    let _ := RealProjectiveSpace.cwComplex 2
    Nontrivial (RealProjectiveSpace 2) ∧
      RelCWComplex.cellDim (univ : Set (RealProjectiveSpace 2)) = (2 : ℕ∞) ∧
      ¬ IsAspherical (RealProjectiveSpace 2) x₀ := by
  let _ := RealProjectiveSpace.cwComplex 2
  have _ := RealProjectiveSpace.finite_cwComplex (n := 2)
  have _ := (RealProjectiveSpace.finite_cwComplex (n := 2)).toFiniteDimensional
  obtain ⟨y₀, hy₀⟩ := RealProjectiveSpace.mk_surjective 2 x₀
  subst hy₀
  let e := RealProjectiveSpace.fundamentalGroupMulEquiv 2 le_rfl ⟨y₀, rfl⟩
  have hnt : Nontrivial (RealProjectiveSpace 2) := by
    let p₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let p₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    refine ⟨⟨RealProjectiveSpace.mk 2 p₀, RealProjectiveSpace.mk 2 p₁, fun h ↦ ?_⟩⟩
    rw [RealProjectiveSpace.mk_eq_mk_iff] at h
    rcases h with h | h <;>
    · have := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (x : EuclideanSpace ℝ (Fin 3)) 0) h
      simp [p₀, p₁] at this
  have hdim : RelCWComplex.cellDim (univ : Set (RealProjectiveSpace 2)) = (2 : ℕ∞) :=
    CWComplex.cellDim_realProjectiveSpace 2
  have htor : ¬ IsMulTorsionFree (FundamentalGroup (RealProjectiveSpace 2)
      (RealProjectiveSpace.mk 2 y₀)) := by
    intro htf
    have hfin : IsOfFinOrder (e.symm (-1 : ℤˣ)) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by rw [← map_pow]; simp⟩
    have h1 : (-1 : ℤˣ) = 1 := by simpa using congrArg e hfin.eq_one'
    exact absurd h1 (by decide)
  exact ⟨hnt, hdim, not_isAspherical_of_not_isMulTorsionFree_of_finiteDimensional htor⟩

/-- **Nonexistence of finite-dimensional `K(ℤ/2ℤ, 1)` CW models**: no finite-dimensional
Hausdorff CW complex in any universe can be a `K(Multiplicative (ZMod 2), 1)`. -/
theorem not_isEilenbergMacLaneSpaceOne_zmod2_of_finiteDimensional
    {X : Type w} [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)]
    [RelCWComplex.FiniteDimensional (@univ X)] (x₀ : X) :
    ¬ IsEilenbergMacLaneSpaceOne (Multiplicative (ZMod 2)) X x₀ := by
  refine not_isEilenbergMacLaneSpaceOne_of_not_isMulTorsionFree_of_finiteDimensional ?_
  intro htf
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hgfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by
    change Multiplicative.ofAdd ((2 : ℕ) • (1 : ZMod 2)) = Multiplicative.ofAdd 0; decide⟩
  exact one_ne_zero (Multiplicative.ofAdd.injective hgfin.eq_one')

/-- **Sharpness witness (`S²`, torsion-free `π₁` without asphericity)**: the `2`-sphere `S² ⊆ ℝ³`
has `cellDim = 2` and trivial (hence torsion-free) fundamental group `π₁(S²) = 1`, yet its
`2`-nd homology `H_2(S²; ℤ)` is nontrivial while `H_2(π₁(S²), ℤ) = 0`, separating torsion-freeness
of `π₁` from asphericity. -/
theorem sphere_two_torsionFree_not_isAspherical :
    let _ := sphereCWComplex (Fintype.card_fin 3)
    let S2 : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
    let _ := cwComplexUniv S2
    let x₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp [S2]⟩
    Nontrivial S2 ∧
      RelCWComplex.cellDim (univ : Set S2) = (2 : ℕ∞) ∧
      IsMulTorsionFree (FundamentalGroup S2 x₀) ∧
      Nontrivial (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of S2)) ∧
      IsZero (groupHomology (Rep.trivial ℤ (FundamentalGroup S2 x₀) ℤ) 2) ∧
      ¬ IsAspherical S2 x₀ := by
  let _ := sphereCWComplex (Fintype.card_fin 3)
  let S2 : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
  let _ := cwComplexUniv S2
  let x₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp [S2]⟩
  have hnt : Nontrivial S2 := ⟨⟨x₀, -x₀, fun h ↦ by
    have h0 : (x₀ : EuclideanSpace ℝ (Fin 3)) 0 = -(x₀ : EuclideanSpace ℝ (Fin 3)) 0 :=
      congrArg (fun x : S2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 0) h
    have hval : (1 : ℝ) = -1 := by simpa [x₀] using h0
    norm_num at hval⟩⟩
  have hdim : RelCWComplex.cellDim (univ : Set S2) = (2 : ℕ∞) := by
    rw [cellDim_cwComplexUniv, CWComplex.cellDim_sphere (Fintype.card_fin 3)]; rfl
  have hsc : SimplyConnectedSpace S2 := simplyConnectedSpace_sphere_euclideanSpace le_rfl
  have hsub : Subsingleton (FundamentalGroup S2 x₀) := inferInstance
  have htf : IsMulTorsionFree (FundamentalGroup S2 x₀) :=
    IsMulTorsionFree.of_not_isOfFinOrder fun g hne _ ↦ hne (Subsingleton.elim g 1)
  have hzero_gp : IsZero (groupHomology (Rep.trivial ℤ (FundamentalGroup S2 x₀) ℤ) 2) :=
    isZero_groupHomology_succ_of_subsingleton (Rep.trivial ℤ (FundamentalGroup S2 x₀) ℤ) 1
  have hrank : Module.finrank ℤ (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of S2)) = 1 := by
    simpa using ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
      (k := ℤ) (ModuleCat.of ℤ ℤ) (E := EuclideanSpace ℝ (Fin 3))
      (d := 2) (finrank_euclideanSpace_fin (n := 3)) 2
  have hnt_hom : Nontrivial (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of S2)) := by
    by_contra hsub_hom
    have _ : Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of S2)) :=
      not_nontrivial_iff_subsingleton.mp hsub_hom
    rw [Module.finrank_zero_of_subsingleton] at hrank; exact zero_ne_one hrank
  have _ := RelCWComplex.finiteDimensional_of_cellDim_le hdim.le
  have hnot_asph : ¬ IsAspherical S2 x₀ := by
    intro hasph
    have hK : IsEilenbergMacLaneSpaceOne (FundamentalGroup S2 x₀) S2 x₀ :=
      hasph.isEilenbergMacLaneSpaceOne_fundamentalGroup
    obtain ⟨hiso⟩ := IsEilenbergMacLaneSpaceOne.nonempty_groupHomology_trivial_iso_singular hK ℤ 2
    have hsub_s2 : Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of S2)) :=
      ModuleCat.isZero_iff_subsingleton.mp (hzero_gp.of_iso hiso.symm)
    exact not_subsingleton _ hsub_s2
  exact ⟨hnt, hdim, htf, hnt_hom, hzero_gp, hnot_asph⟩

end Witnesses

end AlgebraicTopology
