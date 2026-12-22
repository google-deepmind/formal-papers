module

public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.CellAttachment
public import PaperLib.Combinatorics.PolygonalComplex.Realization.FaceBoundary
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.CWComplex.Abstract.AttachCells
public import TauCeti.Topology.CWComplex.Abstract.CellAttachment
public import TauCeti.Topology.CWComplex.Abstract.Trans

import Mathlib.Topology.WithTopology
import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Topology.Category.TopCat.RelativeCellComplex
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.CWComplex.Abstract.OpenCell
import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression

/-!
# Topological CW-Complex Realization of Polygonal Complexes: Construction and Point-Set API

This module constructs the canonical 2-dimensional CW-complex geometric realization
`C.Realization` of any `TauCeti.PolygonalComplex.{0, 0, 0}` on genuine `Mathlib` and `TauCeti`
topological spaces, starting from the discrete vertex space, attaching 1-disks for geometric edges
to form `C.OneSkeleton`, and attaching 2-disks for faces along `C.faceBoundaryPath f` to form
`C.Realization`.

## Main declarations

- **Disk and Polar-Coordinate Helpers**:
  `diskOneHomeomorphI`, `diskBoundaryOneHomeomorphBool`, `diskBoundaryTwoHomeomorphCircle`,
  `diskTwoHomeomorphComplexClosedBall`, `diskTwoPolar`, `diskTwoRadius`, `diskTwoAngle`.
- **1-Skeleton and 2-Dimensional CW Realization**:
  `VertSpace`, `geomEdgeRep`, `edgeAttachingMap`, `OneSkeleton`, `oneSkeletonVert`,
  `oneSkeletonEdge`, `dartPathTop`, `dartPathTop_rev`, `oneSkeletonLift`, `oneSkeleton_hom_ext`,
  `serrePathToTopPath`, `faceBoundaryPath`, `faceBoundaryPath_homotopic_serrePathToTopPath`,
  `faceAttachingMap`, `Realization`, `realizationIncl`, `realizationVert`, `realizationFace`,
  `instT2SpaceOneSkeleton`, `instCWComplexOneSkeleton`, `instT2SpaceRealization`,
  `instCWComplexRealization`, `instFiniteDimensionalRealization`, `instFiniteRealization`,
  `instLocallyPathConnectedSpaceRealization`, `instSemilocallySimplyConnectedSpaceRealization`,
  `cellZeroEquivRealization`, `cellOneEquivRealization`, `cellTwoEquivRealization`,
  `isEmpty_cell_realization`.

## References

* Natalia S. Dergacheva, Anton A. Klyachko, *Forester's lattices and small non-Leighton
  complexes*, arXiv:2407.06680 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology unitInterval
open scoped ContinuousMap

namespace TauCeti.PolygonalComplex

/-! ### 1. Helper Geometry on Disks, Circles, and Unit Intervals -/

section DiskHelpers

/-- The standard homeomorphism from `TopCat.disk.{0} 1` to `unitInterval`, via
`TauCeti.diskHomeomorphCube 1` and evaluation at `0 : Fin 1`. -/
def diskOneHomeomorphI : TopCat.disk.{0} 1 ≃ₜ I :=
  (TauCeti.diskHomeomorphCube.{0} 1).trans (Homeomorph.funUnique (Fin 1) I)

private lemma diskBoundaryOne_coord_eq_one_or_neg_one (s : TopCat.diskBoundary.{0} 1) :
    ((s : ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
        EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨
      ((s : ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
        EuclideanSpace ℝ (Fin 1)) 0 = -1 :=
  sq_eq_one_iff.mp (TauCeti.sq_diskBoundary_one_eq_one s)

/-- The canonical homeomorphism `TopCat.diskBoundary.{0} 1 ≃ₜ Bool` sending coordinate `-1` to
`false` and coordinate `+1` to `true`. -/
def diskBoundaryOneHomeomorphBool : TopCat.diskBoundary.{0} 1 ≃ₜ Bool where
  toFun s := decide (0 < ((s : ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
    EuclideanSpace ℝ (Fin 1)) 0)
  invFun b :=
    ULift.up ⟨EuclideanSpace.single 0 (if b then (1 : ℝ) else -1), by
      rw [mem_sphere_zero_iff_norm]; cases b <;> simp⟩
  left_inv s := by
    apply TauCeti.diskBoundary_one_ext
    rcases diskBoundaryOne_coord_eq_one_or_neg_one s with h | h <;> simp [h]
  right_inv b := by cases b <;> simp
  continuous_toFun := by
    have hfin : Finite (TopCat.diskBoundary.{0} 1) :=
      Finite.of_injective (fun x : TopCat.diskBoundary.{0} 1 ↦
        decide (0 < ((x : ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
          EuclideanSpace ℝ (Fin 1)) 0)) fun x y hxy ↦ by
        apply TauCeti.diskBoundary_one_ext
        rcases diskBoundaryOne_coord_eq_one_or_neg_one x with hx | hx <;>
          rcases diskBoundaryOne_coord_eq_one_or_neg_one y with hy | hy <;>
          simp [hx, hy] at hxy ⊢ <;> norm_num at hxy
    have : DiscreteTopology (TopCat.diskBoundary.{0} 1) := Finite.instDiscreteTopology
    exact continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp]
theorem diskOneHomeomorphI_diskBoundaryInclusion_false :
    diskOneHomeomorphI (TopCat.diskBoundaryInclusion.{0} 1
      (diskBoundaryOneHomeomorphBool.symm false)) = 0 := by
  change (TauCeti.diskHomeomorphCube.{0} 1
    (TopCat.diskBoundaryInclusion.{0} 1 (diskBoundaryOneHomeomorphBool.symm false))) 0 = 0
  rw [TauCeti.diskHomeomorphCube_one_of_neg _ ⟨_, rfl⟩ (by
    rw [TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down]
    change ((EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) 0 < 0; simp)]

@[simp]
theorem diskOneHomeomorphI_diskBoundaryInclusion_true :
    diskOneHomeomorphI (TopCat.diskBoundaryInclusion.{0} 1
      (diskBoundaryOneHomeomorphBool.symm true)) = 1 := by
  change (TauCeti.diskHomeomorphCube.{0} 1
    (TopCat.diskBoundaryInclusion.{0} 1 (diskBoundaryOneHomeomorphBool.symm true))) 0 = 1
  rw [TauCeti.diskHomeomorphCube_one_of_pos _ ⟨_, rfl⟩ (by
    rw [TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down]
    change 0 < ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) 0; simp)]

/-- The canonical homeomorphism `TopCat.diskBoundary.{0} 2 ≃ₜ Circle`. -/
def diskBoundaryTwoHomeomorphCircle : TopCat.diskBoundary.{0} 2 ≃ₜ Circle :=
  TauCeti.sphereOneHomeomorphCircle.{0}.trans Homeomorph.ulift

/-- The closed Euclidean 2-disk `TopCat.disk.{0} 2` is homeomorphic to
`Metric.closedBall (0 : ℂ) 1`. -/
def diskTwoHomeomorphComplexClosedBall :
    TopCat.disk.{0} 2 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
  (Complex.orthonormalBasisOneI.repr.closedBallHomeomorphDisk.{0}).symm

theorem coe_diskTwoHomeomorphComplexClosedBall_apply (x : TopCat.disk.{0} 2) :
    (diskTwoHomeomorphComplexClosedBall x : ℂ) =
      Complex.orthonormalBasisOneI.repr.symm
        ((x : ULift.{0} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).down :
          EuclideanSpace ℝ (Fin 2)) :=
  LinearIsometryEquiv.coe_closedBallHomeomorphDisk_symm_apply _ x

@[simp]
theorem diskTwoHomeomorphComplexClosedBall_boundary (s : TopCat.diskBoundary.{0} 2) :
    (diskTwoHomeomorphComplexClosedBall (TopCat.diskBoundaryInclusion.{0} 2 s) : ℂ) =
      (diskBoundaryTwoHomeomorphCircle s : ℂ) := by
  have h1 : diskBoundaryTwoHomeomorphCircle s =
      TauCeti.EuclideanSpace.sphereHomeomorphCircle
        (s : ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).down :=
    TauCeti.sphereOneHomeomorphCircle_apply_down s
  rw [coe_diskTwoHomeomorphComplexClosedBall_apply,
    TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down, h1,
    TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply]

@[simp]
theorem diskTwoHomeomorphComplexClosedBall_center :
    (diskTwoHomeomorphComplexClosedBall (TauCeti.diskCenter.{0} 2) : ℂ) = 0 := by
  rw [coe_diskTwoHomeomorphComplexClosedBall_apply, TauCeti.coe_diskCenter_down, map_zero]

/-- Polar coordinate map `I × Circle → TopCat.disk.{0} 2`, `(r, z) ↦ r · z`. -/
def diskTwoPolar (r : I) (z : Circle) : TopCat.disk.{0} 2 :=
  diskTwoHomeomorphComplexClosedBall.symm
    ⟨(r : ℝ) • (z : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg r.property.1, Circle.norm_coe,
          mul_one]
      exact r.property.2⟩

theorem continuous_diskTwoPolar : Continuous (fun p : I × Circle ↦ diskTwoPolar p.1 p.2) :=
  diskTwoHomeomorphComplexClosedBall.symm.continuous.comp
    (Continuous.subtype_mk ((continuous_subtypeVal.comp continuous_fst).smul
      (continuous_subtypeVal.comp continuous_snd)) _)

@[simp]
theorem coe_diskTwoHomeomorphComplexClosedBall_polar (r : I) (z : Circle) :
    (diskTwoHomeomorphComplexClosedBall (diskTwoPolar r z) : ℂ) = (r : ℝ) • (z : ℂ) := by
  simp [diskTwoPolar]

@[simp]
theorem diskTwoPolar_zero (z : Circle) : diskTwoPolar 0 z = TauCeti.diskCenter.{0} 2 := by
  apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
  rw [coe_diskTwoHomeomorphComplexClosedBall_polar, diskTwoHomeomorphComplexClosedBall_center]; simp

@[simp]
theorem diskTwoPolar_one (z : Circle) :
    diskTwoPolar 1 z =
      TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm z) := by
  apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
  rw [coe_diskTwoHomeomorphComplexClosedBall_polar, diskTwoHomeomorphComplexClosedBall_boundary,
    Homeomorph.apply_symm_apply]; simp

/-- The radial norm `r ∈ [0, 1]` of a point of `TopCat.disk.{0} 2`. -/
def diskTwoRadius (x : TopCat.disk.{0} 2) : I :=
  ⟨‖(diskTwoHomeomorphComplexClosedBall x : ℂ)‖, norm_nonneg _,
    mem_closedBall_zero_iff.mp (diskTwoHomeomorphComplexClosedBall x).property⟩

@[simp]
theorem diskTwoRadius_center : diskTwoRadius (TauCeti.diskCenter.{0} 2) = 0 := by
  ext; change ‖(diskTwoHomeomorphComplexClosedBall (TauCeti.diskCenter.{0} 2) : ℂ)‖ = 0
  rw [diskTwoHomeomorphComplexClosedBall_center, norm_zero]

@[simp]
theorem diskTwoRadius_diskTwoPolar (r : I) (z : Circle) : diskTwoRadius (diskTwoPolar r z) = r := by
  ext
  change ‖(diskTwoHomeomorphComplexClosedBall (diskTwoPolar r z) : ℂ)‖ = (r : ℝ)
  rw [coe_diskTwoHomeomorphComplexClosedBall_polar, norm_smul, Real.norm_of_nonneg r.property.1,
    Circle.norm_coe, mul_one]

/-- Angular projection `TopCat.disk.{0} 2 \ {0} → Circle`. -/
def diskTwoAngle (x : TopCat.disk.{0} 2) (hx : x ≠ TauCeti.diskCenter.{0} 2) : Circle :=
  ⟨‖(diskTwoHomeomorphComplexClosedBall x : ℂ)‖⁻¹ • (diskTwoHomeomorphComplexClosedBall x : ℂ), by
    have hne : (diskTwoHomeomorphComplexClosedBall x : ℂ) ≠ 0 := fun h0 ↦ hx <|
      diskTwoHomeomorphComplexClosedBall.injective <| Subtype.ext <| by
        rw [diskTwoHomeomorphComplexClosedBall_center]; exact h0
    exact mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hne)⟩

theorem diskTwoPolar_radius_angle (x : TopCat.disk.{0} 2) (hx : x ≠ TauCeti.diskCenter.{0} 2) :
    diskTwoPolar (diskTwoRadius x) (diskTwoAngle x hx) = x := by
  apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
  have hne : ‖(diskTwoHomeomorphComplexClosedBall x : ℂ)‖ ≠ 0 := fun h0 ↦ hx <|
    diskTwoHomeomorphComplexClosedBall.injective <| Subtype.ext <| by
      rw [diskTwoHomeomorphComplexClosedBall_center]; exact norm_eq_zero.mp h0
  rw [coe_diskTwoHomeomorphComplexClosedBall_polar]
  change ‖(diskTwoHomeomorphComplexClosedBall x : ℂ)‖ •
    (‖(diskTwoHomeomorphComplexClosedBall x : ℂ)‖⁻¹ •
      (diskTwoHomeomorphComplexClosedBall x : ℂ)) = _
  rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

theorem diskTwoPolar_surjective :
    Function.Surjective (fun p : I × Circle ↦ diskTwoPolar p.1 p.2) := fun x ↦ by
  by_cases hx : x = TauCeti.diskCenter.{0} 2
  · exact ⟨(0, 1), by simp [hx]⟩
  · exact ⟨(diskTwoRadius x, diskTwoAngle x hx), diskTwoPolar_radius_angle x hx⟩

theorem diskTwoPolar_eq_iff {r₁ r₂ : I} {z₁ z₂ : Circle} :
    diskTwoPolar r₁ z₁ = diskTwoPolar r₂ z₂ ↔ (r₁ = 0 ∧ r₂ = 0) ∨ (r₁ = r₂ ∧ z₁ = z₂) := by
  constructor
  · intro h
    have hr : r₁ = r₂ := by simpa using congrArg diskTwoRadius h
    subst hr
    by_cases h0 : r₁ = 0
    · exact Or.inl ⟨h0, h0⟩
    · right; refine ⟨rfl, ?_⟩
      have hc := congrArg (fun x ↦ (diskTwoHomeomorphComplexClosedBall x : ℂ)) h
      rw [coe_diskTwoHomeomorphComplexClosedBall_polar,
        coe_diskTwoHomeomorphComplexClosedBall_polar] at hc
      exact Subtype.ext (smul_right_injective ℂ (fun h' ↦ h0 (Subtype.ext h')) hc)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

theorem diskTwoPolar_isQuotientMap :
    IsQuotientMap (fun p : I × Circle ↦ diskTwoPolar p.1 p.2) :=
  continuous_diskTwoPolar.isClosedMap.isQuotientMap continuous_diskTwoPolar diskTwoPolar_surjective

end DiskHelpers

/-! ### 2. The 1-Skeleton and 2-Dimensional CW Realization -/

section RealizationDef

variable (C : PolygonalComplex.{0, 0, 0})

/-- The discrete topological space of vertices of `C`. -/
abbrev VertSpace : TopCat.{0} := TopCat.of (WithTopology C.graph.V ⊥)

private instance instDiscreteTopologyVertSpace :
    DiscreteTopology (WithTopology C.graph.V ⊥) := ⟨rfl⟩

/-- Canonical chosen representative dart of a geometric edge `e : C.graph.GeomEdge`. -/
def geomEdgeRep (e : C.graph.GeomEdge) : C.graph.E :=
  (C.graph.toGeomEdge_surjective e).choose

@[simp]
theorem toGeomEdge_geomEdgeRep (e : C.graph.GeomEdge) :
    C.graph.toGeomEdge (C.geomEdgeRep e) = e :=
  (C.graph.toGeomEdge_surjective e).choose_spec

theorem dart_eq_geomEdgeRep_or_rev (d : C.graph.E) :
    d = C.geomEdgeRep (C.graph.toGeomEdge d) ∨
      d = C.graph.rev (C.geomEdgeRep (C.graph.toGeomEdge d)) :=
  C.graph.toGeomEdge_eq_toGeomEdge_iff.mp (C.toGeomEdge_geomEdgeRep (C.graph.toGeomEdge d))

/-- The attaching map `∂𝔻¹ → C.VertSpace` for a geometric edge `e : C.graph.GeomEdge`. -/
def edgeAttachingMap (e : C.graph.GeomEdge) : TopCat.diskBoundary.{0} 1 ⟶ C.VertSpace :=
  TopCat.ofHom ⟨fun s ↦
    WithTopology.toTopology ⊥
      (cond (diskBoundaryOneHomeomorphBool s)
        (C.graph.tgt (C.geomEdgeRep e)) (C.graph.src (C.geomEdgeRep e))),
    have : DiscreteTopology (TopCat.diskBoundary.{0} 1) :=
      diskBoundaryOneHomeomorphBool.isEmbedding.discreteTopology
    continuous_of_discreteTopology (α := TopCat.diskBoundary.{0} 1)⟩

theorem edgeAttachingMap_apply (e : C.graph.GeomEdge) (s : TopCat.diskBoundary.{0} 1) :
    C.edgeAttachingMap e s = WithTopology.toTopology ⊥ (cond (diskBoundaryOneHomeomorphBool s)
      (C.graph.tgt (C.geomEdgeRep e)) (C.graph.src (C.geomEdgeRep e))) := by
  unfold edgeAttachingMap; rfl

/-- The topological 1-skeleton of `C`, obtained by attaching one 1-disk `𝔻¹` to the discrete
vertex space for each geometric edge `e : C.graph.GeomEdge`. -/
abbrev OneSkeleton : Type := (TauCeti.cellAttachment C.edgeAttachingMap : TopCat.{0})

/-- `C.OneSkeleton` is Hausdorff. -/
instance instT2SpaceOneSkeleton : T2Space C.OneSkeleton :=
  TauCeti.instT2SpaceCellAttachment C.edgeAttachingMap

/-- `C.OneSkeleton` is locally path-connected. -/
instance instLocallyPathConnectedSpaceOneSkeleton : LocallyPathConnectedSpace C.OneSkeleton :=
  TauCeti.instLocallyPathConnectedSpaceCellAttachment C.edgeAttachingMap

/-- `C.OneSkeleton` is semilocally simply connected. -/
instance instSemilocallySimplyConnectedSpaceOneSkeleton :
    SemilocallySimplyConnectedSpace C.OneSkeleton :=
  TauCeti.instSemilocallySimplyConnectedSpaceCellAttachment C.edgeAttachingMap

/-- The discrete vertex space has no cells of dimension `≥ 1`. -/
theorem isEmpty_cell_vertSpace {m : ℕ} (hm : 1 ≤ m) :
    IsEmpty (Topology.RelCWComplex.cell (univ : Set C.VertSpace) m) := by
  cases m with | zero => omega | succ _ => exact inferInstanceAs (IsEmpty PEmpty)

/-- The 1-cell attachment for `C.OneSkeleton` attaches no cells of dimension `< 1`. -/
theorem isEmpty_attachCells_edge {m : ℕ} (hm : m < 1) :
    IsEmpty ((TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).toRelativeCWComplex.attachCells
      m (not_isMax m)).ι :=
  (TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).isEmpty_toRelativeCWComplex_attachCells_ι
    (by omega) _

/-- The canonical 1-dimensional CW-complex structure on `C.OneSkeleton`. -/
instance instCWComplexOneSkeleton : Topology.CWComplex (univ : Set C.OneSkeleton) :=
  (TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).toRelativeCWComplex.cwComplexTrans
    (N := 1) (fun _ hm ↦ C.isEmpty_cell_vertSpace hm) (fun _ hm ↦ C.isEmpty_attachCells_edge hm)

/-- `C.OneSkeleton` has no cells of dimension `≥ 2`. -/
theorem isEmpty_cell_oneSkeleton {m : ℕ} (hm : 2 ≤ m) :
    IsEmpty (Topology.RelCWComplex.cell (univ : Set C.OneSkeleton) m) := by
  have heq := (TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).toRelativeCWComplex
    |>.cwComplexTransCellEquiv (N := 1) (fun _ h ↦ C.isEmpty_cell_vertSpace h)
      (fun _ h ↦ C.isEmpty_attachCells_edge h) m
  have := C.isEmpty_cell_vertSpace (m := m) (by omega)
  have := (TauCeti.cellAttachmentAttachCells C.edgeAttachingMap)
    |>.isEmpty_toRelativeCWComplex_attachCells_ι (k := m) (by omega) (not_isMax m)
  exact heq.isEmpty_congr.mpr inferInstance

/-- The 0-cells of `C.OneSkeleton` are in bijection with `C.graph.V`. -/
def cellZeroEquivOneSkeleton :
    Topology.RelCWComplex.cell (univ : Set C.OneSkeleton) 0 ≃ C.graph.V :=
  have := C.isEmpty_attachCells_edge (m := 0) (by omega)
  ((TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).toRelativeCWComplex
    |>.cwComplexTransCellEquiv (N := 1) (fun _ h ↦ C.isEmpty_cell_vertSpace h)
      (fun _ h ↦ C.isEmpty_attachCells_edge h) 0).trans
    ((Equiv.sumEmpty _ _).trans ((Equiv.Set.univ (WithTopology C.graph.V ⊥)).trans
      ⟨WithTopology.ofTopology, WithTopology.toTopology ⊥, fun _ ↦ rfl, fun _ ↦ rfl⟩))

/-- The 1-cells of `C.OneSkeleton` are in bijection with `C.graph.GeomEdge`. -/
def cellOneEquivOneSkeleton :
    Topology.RelCWComplex.cell (univ : Set C.OneSkeleton) 1 ≃ C.graph.GeomEdge :=
  have := C.isEmpty_cell_vertSpace (m := 1) le_rfl
  ((TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).toRelativeCWComplex
    |>.cwComplexTransCellEquiv (N := 1) (fun _ h ↦ C.isEmpty_cell_vertSpace h)
      (fun _ h ↦ C.isEmpty_attachCells_edge h) 1).trans
    ((Equiv.emptySum _ _).trans
      (TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).toRelativeCWComplexAttachCellsEquiv)

/-- Inclusion of a vertex `v : C.graph.V` into `C.OneSkeleton`. -/
def oneSkeletonVert (v : C.graph.V) : C.OneSkeleton :=
  TauCeti.cellAttachmentIncl C.edgeAttachingMap (WithTopology.toTopology ⊥ v)

theorem oneSkeletonVert_def (v : C.graph.V) :
    C.oneSkeletonVert v =
      TauCeti.cellAttachmentIncl C.edgeAttachingMap (WithTopology.toTopology ⊥ v) := by
  unfold oneSkeletonVert; rfl

/-- Characteristic map of a geometric edge `e : C.graph.GeomEdge` into `C.OneSkeleton`. -/
def oneSkeletonEdge (e : C.graph.GeomEdge) : C(I, C.OneSkeleton) :=
  (TauCeti.cellAttachmentCell C.edgeAttachingMap e).hom.comp
    ⟨diskOneHomeomorphI.symm, diskOneHomeomorphI.symm.continuous⟩

theorem oneSkeletonEdge_def (e : C.graph.GeomEdge) (t : I) :
    C.oneSkeletonEdge e t =
      TauCeti.cellAttachmentCell C.edgeAttachingMap e (diskOneHomeomorphI.symm t) := by
  unfold oneSkeletonEdge; rfl

@[simp]
theorem oneSkeletonEdge_zero (e : C.graph.GeomEdge) :
    C.oneSkeletonEdge e 0 = C.oneSkeletonVert (C.graph.src (C.geomEdgeRep e)) := by
  have h0 : diskOneHomeomorphI.symm 0 =
      TopCat.diskBoundaryInclusion.{0} 1 (diskBoundaryOneHomeomorphBool.symm false) :=
    diskOneHomeomorphI.injective (by simp)
  change TauCeti.cellAttachmentCell C.edgeAttachingMap e (diskOneHomeomorphI.symm 0) = _
  rw [h0, ← ConcreteCategory.comp_apply, ← TauCeti.cellAttachment_boundary,
    ConcreteCategory.comp_apply]
  change TauCeti.cellAttachmentIncl C.edgeAttachingMap (WithTopology.toTopology ⊥
    (cond (diskBoundaryOneHomeomorphBool (diskBoundaryOneHomeomorphBool.symm false))
      (C.graph.tgt (C.geomEdgeRep e)) (C.graph.src (C.geomEdgeRep e)))) = _
  rw [Homeomorph.apply_symm_apply]; rfl

@[simp]
theorem oneSkeletonEdge_one (e : C.graph.GeomEdge) :
    C.oneSkeletonEdge e 1 = C.oneSkeletonVert (C.graph.tgt (C.geomEdgeRep e)) := by
  have h1 : diskOneHomeomorphI.symm 1 =
      TopCat.diskBoundaryInclusion.{0} 1 (diskBoundaryOneHomeomorphBool.symm true) :=
    diskOneHomeomorphI.injective (by simp)
  change TauCeti.cellAttachmentCell C.edgeAttachingMap e (diskOneHomeomorphI.symm 1) = _
  rw [h1, ← ConcreteCategory.comp_apply, ← TauCeti.cellAttachment_boundary,
    ConcreteCategory.comp_apply]
  change TauCeti.cellAttachmentIncl C.edgeAttachingMap (WithTopology.toTopology ⊥
    (cond (diskBoundaryOneHomeomorphBool (diskBoundaryOneHomeomorphBool.symm true))
      (C.graph.tgt (C.geomEdgeRep e)) (C.graph.src (C.geomEdgeRep e)))) = _
  rw [Homeomorph.apply_symm_apply]; rfl

/-- The canonical continuous path in `C.OneSkeleton` traversing a dart `d : C.graph.E` from
`C.oneSkeletonVert (C.graph.src d)` to `C.oneSkeletonVert (C.graph.tgt d)`. -/
def dartPathTop (d : C.graph.E) :
    Path (C.oneSkeletonVert (C.graph.src d)) (C.oneSkeletonVert (C.graph.tgt d)) := by
  classical
  let e := C.graph.toGeomEdge d
  exact
    { toFun t := C.oneSkeletonEdge e (if d = C.geomEdgeRep e then t else unitInterval.symm t)
      continuous_toFun := (C.oneSkeletonEdge e).continuous.comp
        (by split_ifs <;> [exact continuous_id; exact unitInterval.continuous_symm])
      source' := by
        split_ifs with h
        · rw [C.oneSkeletonEdge_zero, h]
        · rw [unitInterval.symm_zero, C.oneSkeletonEdge_one,
            (C.dart_eq_geomEdgeRep_or_rev d).resolve_left h, C.graph.src_rev]
      target' := by
        split_ifs with h
        · rw [C.oneSkeletonEdge_one, h]
        · rw [unitInterval.symm_one, C.oneSkeletonEdge_zero,
            (C.dart_eq_geomEdgeRep_or_rev d).resolve_left h, C.graph.tgt_rev] }

@[simp]
theorem dartPathTop_geomEdgeRep (e : C.graph.GeomEdge) (t : I) :
    C.dartPathTop (C.geomEdgeRep e) t = C.oneSkeletonEdge e t := by
  classical
  change C.oneSkeletonEdge (C.graph.toGeomEdge (C.geomEdgeRep e))
    (if C.geomEdgeRep e = C.geomEdgeRep (C.graph.toGeomEdge (C.geomEdgeRep e)) then t
      else unitInterval.symm t) = _
  simp only [C.toGeomEdge_geomEdgeRep, ↓reduceIte]

/-- Reversing a dart reverses its topological path in `C.OneSkeleton`. -/
theorem dartPathTop_rev (d : C.graph.E) :
    (C.dartPathTop (C.graph.rev d)).cast
      (congrArg C.oneSkeletonVert (C.graph.src_rev d).symm)
      (congrArg C.oneSkeletonVert (C.graph.tgt_rev d).symm) = (C.dartPathTop d).symm := by
  classical
  ext t
  simp only [Path.cast_coe, Path.symm_apply, dartPathTop, Path.coe_mk_mk,
    C.graph.toGeomEdge_rev, Function.comp_apply]
  set e := C.graph.toGeomEdge d
  rcases C.dart_eq_geomEdgeRep_or_rev d with hd | hd
  · rw [ite_eq_right (by rw [hd]; exact C.graph.rev_ne _), ite_eq_left hd]
  · rw [ite_eq_left (by rw [hd, C.graph.rev_rev]),
      ite_eq_right (by rw [hd]; exact C.graph.rev_ne _), unitInterval.symm_symm]

/-- Build a homotopy on `C.OneSkeleton` between `f₀` and `f₁` relative to `{C.oneSkeletonVert v₀}`
from compatible homotopies on vertices and 1-cells. -/
theorem oneSkeleton_homotopicRel_of_cells (v₀ : C.graph.V)
    (f₀ f₁ : C(C.OneSkeleton, C.OneSkeleton))
    (vPath : ∀ v : C.graph.V, Path (C.oneSkeletonVert v₀) (C.oneSkeletonVert v))
    (hv₀ : ∀ s : I, vPath v₀ s = C.oneSkeletonVert v₀)
    (hf₀v : ∀ v : C.graph.V, f₀ (C.oneSkeletonVert v) = vPath v 0)
    (hf₁v : ∀ v : C.graph.V, f₁ (C.oneSkeletonVert v) = vPath v 1)
    (hG : ∀ e : C.graph.GeomEdge,
      ∃ G : C(I × I, C.OneSkeleton),
        (∀ t, G (0, t) = f₀ (C.oneSkeletonEdge e t)) ∧
        (∀ t, G (1, t) = f₁ (C.oneSkeletonEdge e t)) ∧
        (∀ s, G (s, 0) = vPath (C.graph.src (C.geomEdgeRep e)) s) ∧
        (∀ s, G (s, 1) = vPath (C.graph.tgt (C.geomEdgeRep e)) s)) :
    f₀.HomotopicRel f₁ {C.oneSkeletonVert v₀} := by
  let sq := IsPushout.of_hasPushout (Limits.Sigma.desc C.edgeAttachingMap)
    (Limits.Sigma.map fun _ : C.graph.GeomEdge ↦ TopCat.diskBoundaryInclusion.{0} 1)
  let F_vert : C(I × C.VertSpace, C.OneSkeleton) :=
    ⟨fun sv ↦ vPath (WithTopology.ofTopology sv.2) sv.1,
      continuous_iff_continuousAt.mpr fun ⟨s, v⟩ ↦ by
        have hopen : IsOpen ((univ : Set I) ×ˢ ({v} : Set C.VertSpace)) :=
          isOpen_univ.prod (isOpen_discrete _)
        refine ((vPath (WithTopology.ofTopology v)).continuous.comp continuous_fst).continuousAt
          |>.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds ⟨trivial, rfl⟩) ?_)
        rintro ⟨s', w⟩ ⟨-, hw⟩
        have hweq : w = v := mem_singleton_iff.mp hw
        subst hweq; rfl⟩
  choose G_I hG0 hG1 hGl hGr using hG
  let G_edge (e : C.graph.GeomEdge) : C(I × TopCat.disk.{0} 1, C.OneSkeleton) :=
    (G_I e).comp ((ContinuousMap.id I).prodMap ⟨diskOneHomeomorphI, diskOneHomeomorphI.continuous⟩)
  let G_sigma : C(I × ↑(∐ fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1), C.OneSkeleton) :=
    TopCat.sigmaCylinderDesc (F := fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1) G_edge
  have hFG : ∀ (s : I) (b : ↑(∐ fun _ : C.graph.GeomEdge ↦ TopCat.diskBoundary.{0} 1)),
      F_vert (s, Limits.Sigma.desc C.edgeAttachingMap b) =
        G_sigma (s, Limits.Sigma.map (fun _ ↦ TopCat.diskBoundaryInclusion.{0} 1) b) := by
    intro s b
    obtain ⟨e, x, rfl⟩ := TopCat.exists_sigma_ι_eq
      (fun _ : C.graph.GeomEdge ↦ TopCat.diskBoundary.{0} 1) b
    have h1 : Limits.Sigma.desc C.edgeAttachingMap
        (Limits.Sigma.ι (fun _ : C.graph.GeomEdge ↦ TopCat.diskBoundary.{0} 1) e x) =
        C.edgeAttachingMap e x := by
      rw [← ConcreteCategory.comp_apply, Limits.Sigma.ι_comp_desc]
    have h2 : Limits.Sigma.map (fun _ : C.graph.GeomEdge ↦ TopCat.diskBoundaryInclusion.{0} 1)
        (Limits.Sigma.ι (fun _ : C.graph.GeomEdge ↦ TopCat.diskBoundary.{0} 1) e x) =
        Limits.Sigma.ι (fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1) e
          (TopCat.diskBoundaryInclusion.{0} 1 x) := by
      rw [Limits.Sigma.ι_map_apply]
    rw [h1, h2]
    change F_vert (s, C.edgeAttachingMap e x) = TopCat.sigmaCylinderDesc
      (F := fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1) G_edge
      (s, Limits.Sigma.ι (fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1) e
        (TopCat.diskBoundaryInclusion.{0} 1 x))
    rw [TopCat.sigmaCylinderDesc_ι]
    change _ = G_I e (s, diskOneHomeomorphI (TopCat.diskBoundaryInclusion.{0} 1 x))
    have hx : x = diskBoundaryOneHomeomorphBool.symm (diskBoundaryOneHomeomorphBool x) :=
      (diskBoundaryOneHomeomorphBool.symm_apply_apply x).symm
    conv_rhs => rw [hx]
    cases hbx : diskBoundaryOneHomeomorphBool x
    · rw [diskOneHomeomorphI_diskBoundaryInclusion_false, hGl]
      change vPath (WithTopology.ofTopology (C.edgeAttachingMap e x)) s = _
      rw [C.edgeAttachingMap_apply, hbx]; rfl
    · rw [diskOneHomeomorphI_diskBoundaryInclusion_true, hGr]
      change vPath (WithTopology.ofTopology (C.edgeAttachingMap e x)) s = _
      rw [C.edgeAttachingMap_apply, hbx]; rfl
  let c := TauCeti.cellAttachmentAttachCells C.edgeAttachingMap
  have hcell (e : C.graph.GeomEdge) (y : TopCat.disk.{0} 1) :
      (Limits.pushout.inr (Limits.Sigma.desc C.edgeAttachingMap)
        (Limits.Sigma.map fun _ ↦ TopCat.diskBoundaryInclusion.{0} 1))
        (Limits.Sigma.ι (fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1) e y) =
        C.oneSkeletonEdge e (diskOneHomeomorphI y) := by
    have hc : c.cell (e : c.ι) = TauCeti.cellAttachmentCell C.edgeAttachingMap e :=
      TauCeti.cellAttachmentAttachCells_cell C.edgeAttachingMap e
    have hc' : c.cell (e : c.ι) = c.cofan₂.inj (e : c.ι) ≫ c.g₂ :=
      HomotopicalAlgebra.AttachCells.cell_def (c := c) e
    have hp := ConcreteCategory.congr_hom (hc'.symm.trans hc) y
    refine hp.trans ?_
    rw [C.oneSkeletonEdge_def, Homeomorph.symm_apply_apply]
  let H_cyl : C(I × C.OneSkeleton, C.OneSkeleton) := sq.cylinderDesc F_vert G_sigma hFG
  have hH0 : ∀ x : C.OneSkeleton, H_cyl (0, x) = f₀ x :=
    sq.cylinderDesc_apply_eq F_vert G_sigma hFG 0
      (fun v ↦ by
        change vPath (WithTopology.ofTopology v) 0 =
          f₀ (C.oneSkeletonVert (WithTopology.ofTopology v))
        exact (hf₀v _).symm)
      (fun z ↦ by
        obtain ⟨e, y, rfl⟩ := TopCat.exists_sigma_ι_eq
          (fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1) z
        change TopCat.sigmaCylinderDesc (F := fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1)
          G_edge (0, Limits.Sigma.ι (fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1) e y) =
          f₀ ((Limits.pushout.inr (Limits.Sigma.desc C.edgeAttachingMap)
            (Limits.Sigma.map fun _ ↦ TopCat.diskBoundaryInclusion.{0} 1))
            (Limits.Sigma.ι (fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1) e y))
        rw [TopCat.sigmaCylinderDesc_ι, hcell]
        exact hG0 e (diskOneHomeomorphI y))
  have hH1 : ∀ x : C.OneSkeleton, H_cyl (1, x) = f₁ x :=
    sq.cylinderDesc_apply_eq F_vert G_sigma hFG 1
      (fun v ↦ by
        change vPath (WithTopology.ofTopology v) 1 =
          f₁ (C.oneSkeletonVert (WithTopology.ofTopology v))
        exact (hf₁v _).symm)
      (fun z ↦ by
        obtain ⟨e, y, rfl⟩ := TopCat.exists_sigma_ι_eq
          (fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1) z
        change TopCat.sigmaCylinderDesc (F := fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1)
          G_edge (1, Limits.Sigma.ι (fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1) e y) =
          f₁ ((Limits.pushout.inr (Limits.Sigma.desc C.edgeAttachingMap)
            (Limits.Sigma.map fun _ ↦ TopCat.diskBoundaryInclusion.{0} 1))
            (Limits.Sigma.ι (fun _ : C.graph.GeomEdge ↦ TopCat.disk.{0} 1) e y))
        rw [TopCat.sigmaCylinderDesc_ι, hcell]
        exact hG1 e (diskOneHomeomorphI y))
  exact ⟨{ toContinuousMap := H_cyl
           map_zero_left := hH0
           map_one_left := hH1
           prop' := fun s x hx ↦ by
             rw [mem_singleton_iff.mp hx]
             change sq.cylinderDesc F_vert G_sigma hFG (s,
               (Limits.pushout.inl (Limits.Sigma.desc C.edgeAttachingMap)
                 (Limits.Sigma.map fun _ ↦ TopCat.diskBoundaryInclusion.{0} 1))
                 (WithTopology.toTopology ⊥ v₀)) = f₀ (C.oneSkeletonVert v₀)
             rw [sq.cylinderDesc_inl]
             change vPath v₀ s = f₀ (C.oneSkeletonVert v₀)
             rw [hv₀ s, hf₀v v₀, hv₀ 0] }⟩

private lemma oneSkeletonLiftCompat {Y : Type} [TopologicalSpace Y]
    (fV : C.graph.V → Y)
    (fE : ∀ d : C.graph.E, Path (fV (C.graph.src d)) (fV (C.graph.tgt d)))
    (e : C.graph.GeomEdge) :
    C.edgeAttachingMap e ≫
      TopCat.ofHom ⟨fun v ↦ fV (WithTopology.ofTopology v), continuous_of_discreteTopology⟩ =
      TopCat.diskBoundaryInclusion.{0} 1 ≫
        TopCat.ofHom ⟨fun z ↦ fE (C.geomEdgeRep e) (diskOneHomeomorphI z),
          (fE (C.geomEdgeRep e)).continuous.comp diskOneHomeomorphI.continuous⟩ := by
  ext s
  change fV (cond (diskBoundaryOneHomeomorphBool s)
      (C.graph.tgt (C.geomEdgeRep e)) (C.graph.src (C.geomEdgeRep e))) =
    fE (C.geomEdgeRep e) (diskOneHomeomorphI (TopCat.diskBoundaryInclusion.{0} 1 s))
  conv_rhs => rw [← diskBoundaryOneHomeomorphBool.symm_apply_apply s]
  cases diskBoundaryOneHomeomorphBool s
  · rw [Bool.cond_false, diskOneHomeomorphI_diskBoundaryInclusion_false, Path.source]
  · rw [Bool.cond_true, diskOneHomeomorphI_diskBoundaryInclusion_true, Path.target]

/-- Universal property for continuous maps out of `C.OneSkeleton` into a `Type`. -/
def oneSkeletonLift {Y : Type} [TopologicalSpace Y]
    (fV : C.graph.V → Y)
    (fE : ∀ d : C.graph.E, Path (fV (C.graph.src d)) (fV (C.graph.tgt d)))
    (_hrev : ∀ (d : C.graph.E) (t : I), fE (C.graph.rev d) t = fE d (unitInterval.symm t)) :
    C(C.OneSkeleton, Y) :=
  (TauCeti.cellAttachmentLift C.edgeAttachingMap
    (TopCat.ofHom ⟨fun v ↦ fV (WithTopology.ofTopology v), continuous_of_discreteTopology⟩)
    (fun e ↦ TopCat.ofHom ⟨fun z ↦ fE (C.geomEdgeRep e) (diskOneHomeomorphI z),
      (fE (C.geomEdgeRep e)).continuous.comp diskOneHomeomorphI.continuous⟩)
    (C.oneSkeletonLiftCompat fV fE)).hom

@[simp]
theorem oneSkeletonLift_vert {Y : Type} [TopologicalSpace Y]
    (fV : C.graph.V → Y)
    (fE : ∀ d : C.graph.E, Path (fV (C.graph.src d)) (fV (C.graph.tgt d)))
    (hrev : ∀ (d : C.graph.E) (t : I), fE (C.graph.rev d) t = fE d (unitInterval.symm t))
    (v : C.graph.V) :
    C.oneSkeletonLift fV fE hrev (C.oneSkeletonVert v) = fV v :=
  ConcreteCategory.congr_hom
    (TauCeti.cellAttachmentIncl_lift C.edgeAttachingMap _ _ (C.oneSkeletonLiftCompat fV fE))
    (WithTopology.toTopology ⊥ v)

@[simp]
theorem oneSkeletonLift_dartPathTop {Y : Type} [TopologicalSpace Y]
    (fV : C.graph.V → Y)
    (fE : ∀ d : C.graph.E, Path (fV (C.graph.src d)) (fV (C.graph.tgt d)))
    (hrev : ∀ (d : C.graph.E) (t : I), fE (C.graph.rev d) t = fE d (unitInterval.symm t))
    (d : C.graph.E) (t : I) :
    C.oneSkeletonLift fV fE hrev (C.dartPathTop d t) = fE d t := by
  classical
  set e := C.graph.toGeomEdge d
  have hcell (s : I) :
      C.oneSkeletonLift fV fE hrev (C.oneSkeletonEdge e s) = fE (C.geomEdgeRep e) s := by
    refine (ConcreteCategory.congr_hom
      (TauCeti.cellAttachmentCell_lift C.edgeAttachingMap _ _ (C.oneSkeletonLiftCompat fV fE) e)
      (diskOneHomeomorphI.symm s)).trans ?_
    change fE (C.geomEdgeRep e) (diskOneHomeomorphI (diskOneHomeomorphI.symm s)) = _
    rw [Homeomorph.apply_symm_apply]
  change C.oneSkeletonLift fV fE hrev
    (C.oneSkeletonEdge e (if d = C.geomEdgeRep e then t else unitInterval.symm t)) = fE d t
  rw [hcell]
  split_ifs with h
  · rw [h]
  · rw [(C.dart_eq_geomEdgeRep_or_rev d).resolve_left h, hrev]

/-- Two continuous maps out of `C.OneSkeleton` agreeing on all vertices and `dartPathTop` are equal.
-/
theorem oneSkeleton_hom_ext {Y : Type} [TopologicalSpace Y] {f g : C(C.OneSkeleton, Y)}
    (hV : ∀ v, f (C.oneSkeletonVert v) = g (C.oneSkeletonVert v))
    (hE : ∀ (d : C.graph.E) (t : I), f (C.dartPathTop d t) = g (C.dartPathTop d t)) : f = g := by
  have hfg : TopCat.ofHom f = TopCat.ofHom g := by
    refine (TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).hom_ext ?_ fun e ↦ ?_
    · ext v; exact hV (WithTopology.ofTopology v)
    · ext z
      have hd : C.dartPathTop (C.geomEdgeRep e) (diskOneHomeomorphI z) =
          (TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).cell e z := by
        classical
        have hself : C.graph.toGeomEdge (C.geomEdgeRep e) = e := C.toGeomEdge_geomEdgeRep e
        change C.oneSkeletonEdge (C.graph.toGeomEdge (C.geomEdgeRep e))
          (if C.geomEdgeRep e = C.geomEdgeRep (C.graph.toGeomEdge (C.geomEdgeRep e)) then
            diskOneHomeomorphI z else unitInterval.symm (diskOneHomeomorphI z)) = _
        simp only [hself, ↓reduceIte, oneSkeletonEdge, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
        exact (ConcreteCategory.congr_hom
          (TauCeti.cellAttachmentAttachCells_cell C.edgeAttachingMap e) z).symm
      change f ((TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).cell e z) =
        g ((TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).cell e z)
      rw [← hd]; exact hE (C.geomEdgeRep e) (diskOneHomeomorphI z)
  ext x; exact ConcreteCategory.congr_hom hfg x

/-- Convert a combinatorial path `p : C.graph.Path u v` into a continuous path in
`C.OneSkeleton`. -/
def serrePathToTopPath :
    ∀ {u v : C.graph.V}, C.graph.Path u v →
      Path (C.oneSkeletonVert u) (C.oneSkeletonVert v)
  | _, _, .nil => Path.refl _
  | _, _, .cons p e =>
      (serrePathToTopPath p).trans
        ((C.dartPathTop e.val).cast
          (congrArg C.oneSkeletonVert e.property.1.symm)
          (congrArg C.oneSkeletonVert e.property.2.symm))

@[simp]
theorem serrePathToTopPath_nil (u : C.graph.V) :
    C.serrePathToTopPath (.nil : C.graph.Path u u) = Path.refl (C.oneSkeletonVert u) := by
  unfold serrePathToTopPath; rfl

@[simp]
theorem serrePathToTopPath_cons {u v w : C.graph.V} (p : C.graph.Path u v)
    (e : @Quiver.Hom C.graph.V C.graph.toQuiver v w) :
    C.serrePathToTopPath (p.cons e) =
      (C.serrePathToTopPath p).trans
        ((C.dartPathTop e.val).cast
          (congrArg C.oneSkeletonVert e.property.1.symm)
          (congrArg C.oneSkeletonVert e.property.2.symm)) := by
  rw [serrePathToTopPath]

private def weightedTrans {X : Type*} [TopologicalSpace X] {a b c : X}
    (k : ℕ) (hk : 0 < k) (p : Path a b) (q : Path b c) : Path a c where
  toFun t :=
    if (t : ℝ) * ((k : ℝ) + 1) ≤ (k : ℝ) then
      p (Set.projIcc 0 1 zero_le_one ((t : ℝ) * ((k : ℝ) + 1) / (k : ℝ)))
    else
      q (Set.projIcc 0 1 zero_le_one ((t : ℝ) * ((k : ℝ) + 1) - (k : ℝ)))
  continuous_toFun := by
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    refine continuous_if_le (continuous_subtypeVal.mul continuous_const) continuous_const
      (p.continuous.comp (continuous_projIcc.comp
        ((continuous_subtypeVal.mul continuous_const).div_const _))).continuousOn
      (q.continuous.comp (continuous_projIcc.comp
        ((continuous_subtypeVal.mul continuous_const).sub continuous_const))).continuousOn
      fun t ht ↦ ?_
    rw [(div_eq_one_iff_eq hkpos.ne').mpr ht, sub_eq_zero.mpr ht,
      Set.projIcc_right, Set.projIcc_left]
    exact p.target.trans q.source.symm
  source' := by
    rw [ite_eq_left (by simp : ((0 : I) : ℝ) * ((k : ℝ) + 1) ≤ (k : ℝ)),
      show ((0 : I) : ℝ) * ((k : ℝ) + 1) / (k : ℝ) = 0 by simp, Set.projIcc_left]
    exact p.source
  target' := by
    rw [ite_eq_right (by simp : ¬ (((1 : I) : ℝ) * ((k : ℝ) + 1) ≤ (k : ℝ))),
      show ((1 : I) : ℝ) * ((k : ℝ) + 1) - (k : ℝ) = 1 by simp, Set.projIcc_right]
    exact q.target

private theorem path_reparam_homotopic {X : Type*} [TopologicalSpace X] {a b : X}
    (γ : Path a b) (φ : Path (0 : I) (1 : I)) :
    (γ.reparam φ φ.continuous φ.source φ.target).Homotopic γ :=
  ⟨{ toFun st := γ (Set.Icc.convexComb (φ st.2) st.2 st.1)
     continuous_toFun := γ.continuous.comp (by fun_prop)
     map_zero_left t := by simp [Path.reparam]
     map_one_left t := by simp
     prop' s t ht := by rcases ht with rfl | rfl <;> simp [φ.source, φ.target, Path.reparam] }⟩

private theorem weightedTrans_homotopic_trans {X : Type*} [TopologicalSpace X] {a b c : X}
    (k : ℕ) (hk : 0 < k) (p : Path a b) (q : Path b c) :
    (weightedTrans k hk p q).Homotopic (p.trans q) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let φ : Path (0 : I) (1 : I) :=
    { toFun t :=
        if (t : ℝ) * ((k : ℝ) + 1) ≤ (k : ℝ) then
          Set.projIcc 0 1 zero_le_one ((t : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ)))
        else
          Set.projIcc 0 1 zero_le_one ((1 + ((t : ℝ) * ((k : ℝ) + 1) - (k : ℝ))) / 2)
      continuous_toFun := by
        refine continuous_if_le (continuous_subtypeVal.mul continuous_const) continuous_const
          (continuous_projIcc.comp
            ((continuous_subtypeVal.mul continuous_const).div_const _)).continuousOn
          (continuous_projIcc.comp (((continuous_const.add
            ((continuous_subtypeVal.mul continuous_const).sub
              continuous_const))).div_const _)).continuousOn
          fun t ht ↦ by
            rw [show (t : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ)) = 1 / 2 by
                rw [ht]; field_simp [hkpos.ne'],
              show (1 + ((t : ℝ) * ((k : ℝ) + 1) - (k : ℝ))) / 2 = 1 / 2 by rw [ht]; ring]
      source' := by
        rw [ite_eq_left (by simp : ((0 : I) : ℝ) * ((k : ℝ) + 1) ≤ (k : ℝ)),
          show ((0 : I) : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ)) = 0 by simp, Set.projIcc_left]; rfl
      target' := by
        rw [ite_eq_right (by simp : ¬ (((1 : I) : ℝ) * ((k : ℝ) + 1) ≤ (k : ℝ))),
          show (1 + (((1 : I) : ℝ) * ((k : ℝ) + 1) - (k : ℝ))) / 2 = 1 by simp,
          Set.projIcc_right]; rfl }
  have hcomp : weightedTrans k hk p q = (p.trans q).reparam φ φ.continuous φ.source φ.target := by
    ext t; change weightedTrans k hk p q t = (p.trans q) (φ t)
    dsimp only [weightedTrans, φ, Path.coe_mk_mk]; rw [Path.trans_apply]
    by_cases ht : (t : ℝ) * ((k : ℝ) + 1) ≤ (k : ℝ)
    · rw [ite_eq_left ht, ite_eq_left ht]
      have hhalf : (t : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hproj : (Set.projIcc 0 1 zero_le_one
          ((t : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ))) : ℝ) =
          (t : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ)) :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
          ⟨by have := t.property.1; positivity, hhalf.trans (by norm_num)⟩)
      rw [dite_eq_left (by rw [hproj]; exact hhalf)]
      congr 1; apply Subtype.ext
      change (Set.projIcc 0 1 zero_le_one ((t : ℝ) * ((k : ℝ) + 1) / (k : ℝ)) : ℝ) =
        2 * (Set.projIcc 0 1 zero_le_one ((t : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ))) : ℝ)
      rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
        ⟨by have := t.property.1; positivity, (div_le_one hkpos).mpr ht⟩), hproj]
      field_simp [hkpos.ne']
    · rw [ite_eq_right ht, ite_eq_right ht]
      have hgt : (k : ℝ) < (t : ℝ) * ((k : ℝ) + 1) := lt_of_not_ge ht
      have hle1 : (t : ℝ) * ((k : ℝ) + 1) - (k : ℝ) ≤ 1 := by have := t.property.2; nlinarith
      have hproj : (Set.projIcc 0 1 zero_le_one
          ((1 + ((t : ℝ) * ((k : ℝ) + 1) - (k : ℝ))) / 2) : ℝ) =
          (1 + ((t : ℝ) * ((k : ℝ) + 1) - (k : ℝ))) / 2 :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)
      rw [dite_eq_right (not_le.mpr (by rw [hproj]; linarith))]
      congr 1; apply Subtype.ext
      change (Set.projIcc 0 1 zero_le_one ((t : ℝ) * ((k : ℝ) + 1) - (k : ℝ)) : ℝ) =
        2 * (Set.projIcc 0 1 zero_le_one ((1 + ((t : ℝ) * ((k : ℝ) + 1) - (k : ℝ))) / 2) : ℝ) - 1
      rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, hle1⟩), hproj]; ring
  rw [hcomp]; exact path_reparam_homotopic (p.trans q) φ

private lemma faceVertex_src_side (f : C.Face) {k : ℕ} (hk : k < C.sides f) :
    C.oneSkeletonVert (C.faceVertex f k) = C.oneSkeletonVert (C.graph.src (C.side f ⟨k, hk⟩)) :=
  congrArg C.oneSkeletonVert (C.faceVertex_of_lt f hk)

private lemma faceVertex_tgt_side (f : C.Face) {k : ℕ} (hk : k < C.sides f) :
    C.oneSkeletonVert (C.faceVertex f (k + 1)) =
      C.oneSkeletonVert (C.graph.tgt (C.side f ⟨k, hk⟩)) :=
  congrArg C.oneSkeletonVert (C.faceVertex_tgt f hk).symm

private def facePrefixTop (f : C.Face) :
    ∀ k : ℕ, 0 < k → k ≤ C.sides f →
      Path (C.oneSkeletonVert (C.faceVertex f 0)) (C.oneSkeletonVert (C.faceVertex f k))
  | 0, hk0, _ => absurd hk0 (lt_irrefl 0)
  | 1, _, hk =>
      (C.dartPathTop (C.side f ⟨0, hk⟩)).cast
        (C.faceVertex_src_side f hk) (C.faceVertex_tgt_side f hk)
  | k + 2, _, hk =>
      weightedTrans (k + 1) (Nat.succ_pos k)
        (facePrefixTop f (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hk))
        ((C.dartPathTop (C.side f ⟨k + 1, hk⟩)).cast
          (C.faceVertex_src_side f hk) (C.faceVertex_tgt_side f hk))

private theorem facePrefixTop_homotopic_serrePathToTopPath (C : PolygonalComplex.{0, 0, 0})
    (f : C.Face) :
    ∀ (k : ℕ) (hk0 : 0 < k) (hk : k ≤ C.sides f),
      (facePrefixTop C f k hk0 hk).Homotopic (C.serrePathToTopPath (C.facePrefix f k hk))
  | 0, hk0, _ => absurd hk0 (lt_irrefl 0)
  | 1, _, hk => by
      simp only [facePrefixTop, C.facePrefix_succ f 0 hk, C.facePrefix_zero f,
        serrePathToTopPath_cons, serrePathToTopPath_nil]
      exact (Path.Homotopic.refl_trans _).symm
  | k + 2, _, hk => by
      have ih := facePrefixTop_homotopic_serrePathToTopPath C f (k + 1) (Nat.succ_pos k)
        (Nat.le_of_succ_le hk)
      refine (weightedTrans_homotopic_trans (k + 1) (Nat.succ_pos k) _ _).trans ?_
      rw [C.facePrefix_succ f (k + 1) hk, serrePathToTopPath_cons]
      exact Path.Homotopic.hcomp ih (Path.Homotopic.refl _)

private lemma faceVertex_zero_eq_faceBase (f : C.Face) :
    C.oneSkeletonVert (C.faceBase f) = C.oneSkeletonVert (C.faceVertex f 0) :=
  congrArg C.oneSkeletonVert (C.faceVertex_zero f).symm

private lemma faceVertex_sides_eq_faceBase (f : C.Face) :
    C.oneSkeletonVert (C.faceBase f) = C.oneSkeletonVert (C.faceVertex f (C.sides f)) :=
  congrArg C.oneSkeletonVert (C.faceVertex_sides f).symm

/-- Uniform piecewise-linear boundary loop of a face `f : C.Face` in `C.OneSkeleton`. -/
def faceBoundaryPath (f : C.Face) :
    Path (C.oneSkeletonVert (C.faceBase f)) (C.oneSkeletonVert (C.faceBase f)) :=
  (C.facePrefixTop f (C.sides f) (C.sides_pos f) le_rfl).cast
    (C.faceVertex_zero_eq_faceBase f) (C.faceVertex_sides_eq_faceBase f)

/-- Naturality of `faceBoundaryPath` under any map `g : C(C'.OneSkeleton, C.OneSkeleton)` carrying
each side dart of `f'` to the corresponding side dart of `f`. -/
theorem map_faceBoundaryPath_eq {C' C : PolygonalComplex.{0, 0, 0}}
    (g : C(C'.OneSkeleton, C.OneSkeleton)) (f' : C'.Face) (f : C.Face)
    (hsides : C.sides f = C'.sides f')
    (hside : ∀ (k : Fin (C'.sides f')) (t : I),
      g (C'.dartPathTop (C'.side f' k) t) =
        C.dartPathTop (C.side f ⟨k.val, hsides.symm ▸ k.isLt⟩) t) (t : I) :
    g (C'.faceBoundaryPath f' t) = C.faceBoundaryPath f t := by
  have hprefix : ∀ (k : ℕ) (hk0 : 0 < k) (hk' : k ≤ C'.sides f') (hk : k ≤ C.sides f) (t : I),
      g (C'.facePrefixTop f' k hk0 hk' t) = C.facePrefixTop f k hk0 hk t := by
    intro k
    induction k with
    | zero => intro hk0; exact absurd hk0 (lt_irrefl 0)
    | succ k ih =>
      cases k with
      | zero =>
        intro _ hk' hk t
        exact hside ⟨0, hk'⟩ t
      | succ k =>
        intro _ hk' hk t
        dsimp only [facePrefixTop, weightedTrans, Path.coe_mk_mk]
        split_ifs
        · exact ih (Nat.succ_pos k) (Nat.le_of_succ_le hk') (Nat.le_of_succ_le hk) _
        · exact hside ⟨k + 1, hk'⟩ _
  have hcast_eq : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : 0 < m₁) (h2 : m₁ ≤ C.sides f)
      (h3 : 0 < m₂) (h4 : m₂ ≤ C.sides f),
      C.facePrefixTop f m₁ h1 h2 t = C.facePrefixTop f m₂ h3 h4 t := by
    rintro m _ rfl _ _ _ _; rfl
  exact (hprefix (C'.sides f') (C'.sides_pos f') le_rfl hsides.symm.le t).trans
    (hcast_eq (C'.sides f') (C.sides f) hsides.symm _ _ _ _)

/-- Transport a path homotopy along endpoint equalities. -/
theorem path_cast_homotopic_cast {X : Type*} [TopologicalSpace X] {a b a' b' : X}
    {p q : Path a b} (h : p.Homotopic q) (ha : a' = a) (hb : b' = b) :
    (p.cast ha hb).Homotopic (q.cast ha hb) := by subst ha hb; exact h

/-- `faceBoundaryPath f` is homotopic (relative to endpoints) to
`serrePathToTopPath (faceBoundary f)`. -/
theorem faceBoundaryPath_homotopic_serrePathToTopPath (f : C.Face) :
    (C.faceBoundaryPath f).Homotopic (C.serrePathToTopPath (C.faceBoundary f)) := by
  have hcast : ∀ {u v u' v' : C.graph.V} (p : C.graph.Path u v) (hu : u = u') (hv : v = v'),
      C.serrePathToTopPath (p.cast hu hv) =
        (C.serrePathToTopPath p).cast
          (congrArg C.oneSkeletonVert hu.symm) (congrArg C.oneSkeletonVert hv.symm) := by
    intro _ _ _ _ p hu hv; subst hu hv; rfl
  unfold faceBoundaryPath
  rw [C.faceBoundary_def, hcast]
  exact path_cast_homotopic_cast
    (facePrefixTop_homotopic_serrePathToTopPath C f (C.sides f) (C.sides_pos f) le_rfl) _ _

/-- Closed-form evaluation of `faceBoundaryPath f t` on the `j`-th segment `[j / n, (j + 1) / n]`
(`n = C.sides f`). -/
theorem faceBoundaryPath_subinterval_eq (f : C.Face) (j : ℕ) (hj : j < C.sides f) (t : I)
    (hlo : j = 0 ∨ (j : ℝ) ≤ (t : ℝ) * (C.sides f : ℝ))
    (hhi : (t : ℝ) * (C.sides f : ℝ) ≤ (j : ℝ) + 1) :
    C.faceBoundaryPath f t =
      C.dartPathTop (C.side f ⟨j, hj⟩)
        (Set.projIcc 0 1 zero_le_one ((t : ℝ) * (C.sides f : ℝ) - (j : ℝ))) := by
  have hprefix : ∀ (k : ℕ) (hk0 : 0 < k) (hk : k ≤ C.sides f) (j : ℕ) (hj : j < k) (t : I),
      (j = 0 ∨ (j : ℝ) ≤ (t : ℝ) * (k : ℝ)) → (t : ℝ) * (k : ℝ) ≤ (j : ℝ) + 1 →
      C.facePrefixTop f k hk0 hk t =
        C.dartPathTop (C.side f ⟨j, Nat.lt_of_lt_of_le hj hk⟩)
          (Set.projIcc 0 1 zero_le_one ((t : ℝ) * (k : ℝ) - (j : ℝ))) := by
    intro k
    induction k with
    | zero => intro hk0; exact absurd hk0 (lt_irrefl 0)
    | succ k ih =>
      cases k with
      | zero =>
        intro _ hk j hj t _ _
        obtain rfl : j = 0 := by omega
        have hproj : Set.projIcc 0 1 zero_le_one ((t : ℝ) * (1 : ℕ) - (0 : ℕ)) = t :=
          Subtype.ext (by simp)
        rw [hproj]; rfl
      | succ k =>
        intro _ hk j hj t hlo hhi
        dsimp only [facePrefixTop, weightedTrans, Path.coe_mk_mk]
        have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        by_cases hjk : j < k + 1
        · have hle : (t : ℝ) * ((k + 1 : ℕ) + 1) ≤ (k + 1 : ℕ) := by
            have hjle : (j : ℝ) + 1 ≤ (k + 1 : ℕ) := by exact_mod_cast hjk
            simpa [Nat.cast_add] using hhi.trans hjle
          rw [ite_eq_left hle]
          set u : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) * ((k + 1 : ℕ) + 1) / (k + 1 : ℕ))
          have hu_mem : (t : ℝ) * ((k + 1 : ℕ) + 1) / (k + 1 : ℕ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (mul_nonneg t.property.1 (by positivity)) hk1pos.le,
                (div_le_one hk1pos).mpr hle⟩
          have huk : (u : ℝ) * (k + 1 : ℕ) = (t : ℝ) * (k + 1 + 1 : ℕ) := by
            have hu : (u : ℝ) = (t : ℝ) * ((k + 1 : ℕ) + 1) / (k + 1 : ℕ) :=
              congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hu_mem)
            rw [hu, div_mul_cancel₀ _ hk1pos.ne']; push_cast; ring
          rw [ih (Nat.succ_pos k) (Nat.le_of_succ_le hk) j hjk u
            (hlo.elim Or.inl fun h ↦ Or.inr (by rw [huk]; simpa using h))
            (by rw [huk]; exact hhi), huk]
        · obtain rfl : j = k + 1 := by omega
          by_cases hbd : (t : ℝ) * ((k + 1 : ℕ) + 1) ≤ (k + 1 : ℕ)
          · have hteq : (t : ℝ) * (k + 1 + 1 : ℕ) = (k + 1 : ℕ) := by
              rcases hlo with h0 | h0
              · omega
              · have hbd' : (t : ℝ) * (k + 1 + 1 : ℕ) ≤ (k + 1 : ℕ) := by
                  simpa [Nat.cast_add] using hbd
                exact le_antisymm hbd' h0
            rw [ite_eq_left hbd]
            set u : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) * ((k + 1 : ℕ) + 1) / (k + 1 : ℕ))
            have hu1 : u = 1 := Subtype.ext <| by
              have hdiv : (t : ℝ) * ((k + 1 : ℕ) + 1) / (k + 1 : ℕ) = 1 := by
                have h' : (t : ℝ) * ((k + 1 : ℕ) + 1) = (k + 1 : ℕ) := by
                  simpa [Nat.cast_add] using hteq
                rw [h', div_self hk1pos.ne']
              dsimp only [u]; rw [hdiv, Set.projIcc_right]; rfl
            rw [hu1, ih (Nat.succ_pos k) (Nat.le_of_succ_le hk) k (lt_add_one k) 1
              (Or.inr (by simp)) (by simp)]
            have h1 : Set.projIcc 0 1 zero_le_one (((1 : I) : ℝ) * (k + 1 : ℕ) - (k : ℝ)) = 1 :=
              Subtype.ext <| by rw [show ((1 : I) : ℝ) * (k + 1 : ℕ) - (k : ℝ) = 1 by
                push_cast; simp, Set.projIcc_right]; rfl
            have h0 : Set.projIcc 0 1 zero_le_one
                ((t : ℝ) * (k + 1 + 1 : ℕ) - ((k + 1 : ℕ) : ℝ)) = 0 :=
              Subtype.ext <| by rw [hteq, sub_self, Set.projIcc_left]; rfl
            rw [h1, h0]
            change C.dartPathTop (C.side f ⟨k, by omega⟩) 1 =
              C.dartPathTop (C.side f ⟨k + 1, hk⟩) 0
            rw [Path.target, Path.source]
            have hk' : k < C.sides f := by omega
            have h1' : C.graph.tgt (C.side f ⟨k, hk'⟩) = C.faceVertex f (k + 1) :=
              C.faceVertex_tgt f hk'
            have h2' : C.graph.src (C.side f ⟨k + 1, hk⟩) = C.faceVertex f (k + 1) :=
              (C.faceVertex_of_lt f hk).symm
            exact congrArg C.oneSkeletonVert (h1'.trans h2'.symm)
          · rw [ite_eq_right hbd]
            have hsub : (t : ℝ) * ((k + 1 : ℕ) + 1) - (k + 1 : ℕ) =
                (t : ℝ) * (k + 1 + 1 : ℕ) - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [hsub]; rfl
  exact hprefix (C.sides f) (C.sides_pos f) le_rfl j hj t hlo hhi

/-- The attaching map `∂𝔻² → C.OneSkeleton` for a face `f : C.Face`. -/
def faceAttachingMap (f : C.Face) : TopCat.diskBoundary.{0} 2 ⟶ TopCat.of C.OneSkeleton :=
  TopCat.ofHom ((C.faceBoundaryPath f).toCircle.comp
    ⟨diskBoundaryTwoHomeomorphCircle, diskBoundaryTwoHomeomorphCircle.continuous⟩)

theorem faceAttachingMap_apply (f : C.Face) (s : TopCat.diskBoundary.{0} 2) :
    C.faceAttachingMap f s =
      (C.faceBoundaryPath f).toCircle (diskBoundaryTwoHomeomorphCircle s) := by
  unfold faceAttachingMap; rfl

/-- The canonical 2-dimensional CW-complex geometric realization of a polygonal complex `C`,
obtained from `C.OneSkeleton` by attaching one 2-disk `𝔻²` for each face `f : C.Face`. -/
abbrev Realization : Type := (TauCeti.cellAttachment C.faceAttachingMap : TopCat.{0})

/-- `C.Realization` is Hausdorff. -/
instance instT2SpaceRealization : T2Space C.Realization :=
  TauCeti.instT2SpaceCellAttachment C.faceAttachingMap

/-- `C.Realization` is locally path-connected. -/
instance instLocallyPathConnectedSpaceRealization : LocallyPathConnectedSpace C.Realization :=
  TauCeti.instLocallyPathConnectedSpaceCellAttachment C.faceAttachingMap

/-- `C.Realization` is semilocally simply connected. -/
instance instSemilocallySimplyConnectedSpaceRealization :
    SemilocallySimplyConnectedSpace C.Realization :=
  TauCeti.instSemilocallySimplyConnectedSpaceCellAttachment C.faceAttachingMap

/-- The 2-cell attachment for `C.Realization` attaches no cells of dimension `< 2`. -/
theorem isEmpty_attachCells_face {m : ℕ} (hm : m < 2) :
    IsEmpty ((TauCeti.cellAttachmentAttachCells C.faceAttachingMap).toRelativeCWComplex.attachCells
      m (not_isMax m)).ι :=
  (TauCeti.cellAttachmentAttachCells C.faceAttachingMap).isEmpty_toRelativeCWComplex_attachCells_ι
    (by omega) _

/-- The canonical 2-dimensional CW-complex structure on `C.Realization`. -/
instance instCWComplexRealization : Topology.CWComplex (univ : Set C.Realization) :=
  (TauCeti.cellAttachmentAttachCells C.faceAttachingMap).toRelativeCWComplex.cwComplexTrans
    (N := 2) (fun _ hm ↦ C.isEmpty_cell_oneSkeleton hm) (fun _ hm ↦ C.isEmpty_attachCells_face hm)

/-- `C.Realization` has no cells of dimension `≥ 3`. -/
theorem isEmpty_cell_realization {m : ℕ} (hm : 3 ≤ m) :
    IsEmpty (Topology.RelCWComplex.cell (univ : Set C.Realization) m) := by
  have heq := (TauCeti.cellAttachmentAttachCells C.faceAttachingMap).toRelativeCWComplex
    |>.cwComplexTransCellEquiv (N := 2) (fun _ h ↦ C.isEmpty_cell_oneSkeleton h)
      (fun _ h ↦ C.isEmpty_attachCells_face h) m
  have := C.isEmpty_cell_oneSkeleton (m := m) (by omega)
  have := (TauCeti.cellAttachmentAttachCells C.faceAttachingMap)
    |>.isEmpty_toRelativeCWComplex_attachCells_ι (k := m) (by omega) (not_isMax m)
  exact heq.isEmpty_congr.mpr inferInstance

/-- `C.Realization` is a finite-dimensional CW complex (dimension `≤ 2`). -/
instance instFiniteDimensionalRealization :
    Topology.RelCWComplex.FiniteDimensional (univ : Set C.Realization) :=
  ⟨Filter.eventually_atTop.mpr ⟨3, fun _ hm ↦ C.isEmpty_cell_realization hm⟩⟩

/-- Bijection between the 0-cells of `C.Realization` and `C.graph.V`. -/
def cellZeroEquivRealization :
    Topology.RelCWComplex.cell (univ : Set C.Realization) 0 ≃ C.graph.V :=
  have := C.isEmpty_attachCells_face (m := 0) (by omega)
  ((TauCeti.cellAttachmentAttachCells C.faceAttachingMap).toRelativeCWComplex
    |>.cwComplexTransCellEquiv (N := 2) (fun _ h ↦ C.isEmpty_cell_oneSkeleton h)
      (fun _ h ↦ C.isEmpty_attachCells_face h) 0).trans
    ((Equiv.sumEmpty _ _).trans C.cellZeroEquivOneSkeleton)

/-- Bijection between the 1-cells of `C.Realization` and `C.graph.GeomEdge`. -/
def cellOneEquivRealization :
    Topology.RelCWComplex.cell (univ : Set C.Realization) 1 ≃ C.graph.GeomEdge :=
  have := C.isEmpty_attachCells_face (m := 1) (by omega)
  ((TauCeti.cellAttachmentAttachCells C.faceAttachingMap).toRelativeCWComplex
    |>.cwComplexTransCellEquiv (N := 2) (fun _ h ↦ C.isEmpty_cell_oneSkeleton h)
      (fun _ h ↦ C.isEmpty_attachCells_face h) 1).trans
    ((Equiv.sumEmpty _ _).trans C.cellOneEquivOneSkeleton)

/-- Bijection between the 2-cells of `C.Realization` and `C.Face`. -/
def cellTwoEquivRealization :
    Topology.RelCWComplex.cell (univ : Set C.Realization) 2 ≃ C.Face :=
  have := C.isEmpty_cell_oneSkeleton (m := 2) le_rfl
  ((TauCeti.cellAttachmentAttachCells C.faceAttachingMap).toRelativeCWComplex
    |>.cwComplexTransCellEquiv (N := 2) (fun _ h ↦ C.isEmpty_cell_oneSkeleton h)
      (fun _ h ↦ C.isEmpty_attachCells_face h) 2).trans
    ((Equiv.emptySum _ _).trans
      (TauCeti.cellAttachmentAttachCells C.faceAttachingMap).toRelativeCWComplexAttachCellsEquiv)

/-- Exact 0-cell count of `C.Realization`. -/
theorem card_cell_zero_realization :
    Nat.card (Topology.RelCWComplex.cell (univ : Set C.Realization) 0) = Nat.card C.graph.V :=
  Nat.card_congr C.cellZeroEquivRealization

/-- Exact 1-cell count of `C.Realization`. -/
theorem card_cell_one_realization :
    Nat.card (Topology.RelCWComplex.cell (univ : Set C.Realization) 1) =
      Nat.card C.graph.GeomEdge :=
  Nat.card_congr C.cellOneEquivRealization

/-- Exact 2-cell count of `C.Realization`. -/
theorem card_cell_two_realization :
    Nat.card (Topology.RelCWComplex.cell (univ : Set C.Realization) 2) = Nat.card C.Face :=
  Nat.card_congr C.cellTwoEquivRealization

/-- A finite polygonal complex has a finite CW-complex realization. -/
instance instFiniteRealization [Finite C.graph.V] [Finite C.graph.E] [Finite C.Face] :
    Topology.RelCWComplex.Finite (univ : Set C.Realization) := by
  have : Finite C.graph.GeomEdge := Finite.of_surjective _ C.graph.toGeomEdge_surjective
  refine { finite_cell := fun n ↦ ?_ }
  match n with
  | 0 => exact Finite.of_equiv _ C.cellZeroEquivRealization.symm
  | 1 => exact Finite.of_equiv _ C.cellOneEquivRealization.symm
  | 2 => exact Finite.of_equiv _ C.cellTwoEquivRealization.symm
  | k + 3 => have := C.isEmpty_cell_realization (m := k + 3) (by omega); infer_instance

/-- The closed inclusion of `C.OneSkeleton` into `C.Realization`. -/
def realizationIncl : C(C.OneSkeleton, C.Realization) :=
  (TauCeti.cellAttachmentIncl C.faceAttachingMap).hom

theorem realizationIncl_def :
    C.realizationIncl = (TauCeti.cellAttachmentIncl C.faceAttachingMap).hom := by
  unfold realizationIncl; rfl

theorem realizationIncl_eq_hom (x : C.OneSkeleton) :
    C.realizationIncl x = TauCeti.cellAttachmentIncl C.faceAttachingMap x := by
  unfold realizationIncl; rfl

theorem surjective_map_realizationIncl_aux (x₀ : C.OneSkeleton)
    (g : _root_.FundamentalGroup C.Realization (C.realizationIncl x₀)) :
    g ∈ Set.range (_root_.FundamentalGroup.map C.realizationIncl x₀) := by
  let c := TauCeti.cellAttachmentAttachCells C.faceAttachingMap
  let _ : Topology.RelCWComplex (univ : Set C.Realization)
      (range (TauCeti.cellAttachmentIncl C.faceAttachingMap)) :=
    c.toRelativeCWComplex.toRelCWComplex
  have hskel : (Topology.RelCWComplex.skeletonLT (univ : Set C.Realization) ((2 : ℕ) : ℕ∞) :
      Set C.Realization) = range (TauCeti.cellAttachmentIncl C.faceAttachingMap) :=
    c.skeletonLT_toRelCWComplex le_rfl
  let γ : Path (C.realizationIncl x₀) (C.realizationIncl x₀) :=
    Quotient.out (_root_.FundamentalGroup.toPath g)
  have hγ : _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
    _root_.FundamentalGroup.fromPath_mk_out g
  let a₀ : range (TauCeti.cellAttachmentIncl C.faceAttachingMap) :=
    ⟨TauCeti.cellAttachmentIncl C.faceAttachingMap x₀, ⟨x₀, rfl⟩⟩
  have ha₀ : (a₀ : C.Realization) = C.realizationIncl x₀ := (C.realizationIncl_eq_hom x₀).symm
  let γU : Path (inclusion (subset_univ (range (TauCeti.cellAttachmentIncl C.faceAttachingMap))) a₀)
      (inclusion (subset_univ (range (TauCeti.cellAttachmentIncl C.faceAttachingMap))) a₀) :=
    { toFun t := ⟨γ t, mem_univ _⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext (γ.source.trans ha₀.symm)
      target' := Subtype.ext (γ.target.trans ha₀.symm) }
  obtain ⟨γ', hγ'⟩ := TauCeti.exists_path_homotopic_skeletonLT (C := (univ : Set C.Realization))
    (n := 1) one_pos (by exact_mod_cast hskel) (subset_univ _) γU
  let e : C.OneSkeleton ≃ₜ range (TauCeti.cellAttachmentIncl C.faceAttachingMap) :=
    (TauCeti.isClosedEmbedding_cellAttachmentIncl C.faceAttachingMap).isEmbedding.toHomeomorph
  have he : e.symm a₀ = x₀ := e.symm_apply_apply x₀
  let γ₁ : Path x₀ x₀ := (γ'.map e.symm.continuous).cast he.symm he.symm
  refine ⟨_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁), ?_⟩
  have hγ₁ : (_root_.FundamentalGroup.map C.realizationIncl x₀)
      (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁)) =
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (γ₁.map C.realizationIncl.continuous)) := rfl
  rw [hγ₁, ← hγ]
  refine congrArg _root_.FundamentalGroup.fromPath (Quotient.sound ?_)
  have hmap : γ₁.map C.realizationIncl.continuous =
      ((γ'.map (continuous_inclusion (subset_univ _))).map continuous_subtypeVal).cast
        ha₀ ha₀ := by
    ext t
    change C.realizationIncl (e.symm (γ' t)) = (γ' t : C.Realization)
    rw [C.realizationIncl_eq_hom]
    exact congrArg Subtype.val (e.apply_symm_apply (γ' t))
  rw [hmap]
  have hγU : (γU.map continuous_subtypeVal).cast ha₀ ha₀ = γ := by ext; rfl
  have hhom : ((γ'.map (continuous_inclusion (subset_univ _))).map
      continuous_subtypeVal).Homotopic (γU.map continuous_subtypeVal) :=
    hγ'.map ⟨Subtype.val, continuous_subtypeVal⟩
  have hhom2 := path_cast_homotopic_cast hhom ha₀ ha₀
  rwa [hγU] at hhom2

theorem range_realizationIncl :
    Set.range C.realizationIncl = Set.range (TauCeti.cellAttachmentIncl C.faceAttachingMap) := by
  unfold realizationIncl; rfl

theorem isClosedEmbedding_realizationIncl : IsClosedEmbedding C.realizationIncl :=
  TauCeti.isClosedEmbedding_cellAttachmentIncl C.faceAttachingMap

/-- Inclusion of a vertex `v : C.graph.V` into `C.Realization`. -/
abbrev realizationVert (v : C.graph.V) : C.Realization :=
  C.realizationIncl (C.oneSkeletonVert v)

/-- Characteristic map of a face `f : C.Face` on the 2-disk `TopCat.disk.{0} 2`. -/
def realizationFace (f : C.Face) : C(TopCat.disk.{0} 2, C.Realization) :=
  (TauCeti.cellAttachmentCell C.faceAttachingMap f).hom

theorem realizationFace_def (f : C.Face) :
    C.realizationFace f = (TauCeti.cellAttachmentCell C.faceAttachingMap f).hom := by
  unfold realizationFace; rfl

/-- Universal descent map out of `C.Realization` into a `Type`. -/
def realizationLift {Z : Type} [TopologicalSpace Z]
    (f₁ : C(C.OneSkeleton, Z))
    (F : ∀ _ : C.Face, TopCat.disk.{0} 2 ⟶ TopCat.of Z)
    (hF : ∀ f : C.Face,
      TopCat.diskBoundaryInclusion.{0} 2 ≫ F f = C.faceAttachingMap f ≫ TopCat.ofHom f₁) :
    C(C.Realization, Z) :=
  (TauCeti.cellAttachmentLift C.faceAttachingMap (TopCat.ofHom f₁) F
    (fun i ↦ (hF i).symm)).hom

@[simp]
theorem realizationLift_comp_incl {Z : Type} [TopologicalSpace Z]
    (f₁ : C(C.OneSkeleton, Z))
    (F : ∀ _ : C.Face, TopCat.disk.{0} 2 ⟶ TopCat.of Z)
    (hF : ∀ f : C.Face,
      TopCat.diskBoundaryInclusion.{0} 2 ≫ F f = C.faceAttachingMap f ≫ TopCat.ofHom f₁) :
    (C.realizationLift f₁ F hF).comp C.realizationIncl = f₁ := by
  ext x
  rw [ContinuousMap.comp_apply, C.realizationIncl_eq_hom]
  unfold realizationLift
  exact ConcreteCategory.congr_hom
    (TauCeti.cellAttachmentIncl_lift C.faceAttachingMap (TopCat.ofHom f₁) F
      (fun i ↦ (hF i).symm)) x

@[simp]
theorem realizationLift_face {Z : Type} [TopologicalSpace Z]
    (f₁ : C(C.OneSkeleton, Z))
    (F : ∀ _ : C.Face, TopCat.disk.{0} 2 ⟶ TopCat.of Z)
    (hF : ∀ f : C.Face,
      TopCat.diskBoundaryInclusion.{0} 2 ≫ F f = C.faceAttachingMap f ≫ TopCat.ofHom f₁)
    (f : C.Face) (z : TopCat.disk.{0} 2) :
    C.realizationLift f₁ F hF (C.realizationFace f z) = F f z := by
  rw [C.realizationFace_def]
  unfold realizationLift
  exact ConcreteCategory.congr_hom
    (TauCeti.cellAttachmentCell_lift C.faceAttachingMap (TopCat.ofHom f₁) F
      (fun i ↦ (hF i).symm) f) z

/-- Two continuous maps out of `C.Realization` that agree on `C.OneSkeleton` and on every face
characteristic map `C.realizationFace f` are equal. -/
theorem realization_hom_ext {Y : Type} [TopologicalSpace Y] {f g : C(C.Realization, Y)}
    (h₁ : ∀ x : C.OneSkeleton, f (C.realizationIncl x) = g (C.realizationIncl x))
    (h₂ : ∀ (φ : C.Face) (z : TopCat.disk.{0} 2),
      f (C.realizationFace φ z) = g (C.realizationFace φ z)) : f = g := by
  have hfg : TopCat.ofHom f = TopCat.ofHom g := by
    refine (TauCeti.cellAttachmentAttachCells C.faceAttachingMap).hom_ext ?_ fun φ ↦ ?_
    · ext x
      change f (TauCeti.cellAttachmentIncl C.faceAttachingMap x) =
        g (TauCeti.cellAttachmentIncl C.faceAttachingMap x)
      rw [← C.realizationIncl_eq_hom]
      exact h₁ x
    · ext z
      let φ' : C.Face := φ
      have hcell : (TauCeti.cellAttachmentAttachCells C.faceAttachingMap).cell φ z =
          C.realizationFace φ' z := by
        rw [C.realizationFace_def]
        exact ConcreteCategory.congr_hom
          (TauCeti.cellAttachmentAttachCells_cell C.faceAttachingMap φ') z
      change f ((TauCeti.cellAttachmentAttachCells C.faceAttachingMap).cell φ z) =
        g ((TauCeti.cellAttachmentAttachCells C.faceAttachingMap).cell φ z)
      rw [hcell]
      exact h₂ φ' z
  ext x; exact ConcreteCategory.congr_hom hfg x

@[simp]
theorem realizationFace_boundary (f : C.Face) (s : TopCat.diskBoundary.{0} 2) :
    C.realizationFace f (TopCat.diskBoundaryInclusion.{0} 2 s) =
      C.realizationIncl ((C.faceBoundaryPath f).toCircle (diskBoundaryTwoHomeomorphCircle s)) := by
  change (TopCat.diskBoundaryInclusion.{0} 2 ≫
    TauCeti.cellAttachmentCell C.faceAttachingMap f) s = _
  rw [← TauCeti.cellAttachment_boundary]
  change TauCeti.cellAttachmentIncl C.faceAttachingMap (C.faceAttachingMap f s) = _
  rfl

theorem realizationFace_polar_one (f : C.Face) (t : I) :
    C.realizationFace f (diskTwoPolar 1 (TauCeti.unitToCircle t)) =
      C.realizationIncl (C.faceBoundaryPath f t) := by
  rw [diskTwoPolar_one, C.realizationFace_boundary, Homeomorph.apply_symm_apply,
    Path.toCircle_unitToCircle]

/-- A subset of `C.OneSkeleton` is closed iff its preimage under every edge characteristic map
`C.oneSkeletonEdge e` is closed. -/
theorem oneSkeleton_isClosed_iff (S : Set C.OneSkeleton) :
    IsClosed S ↔ ∀ e : C.graph.GeomEdge, IsClosed (C.oneSkeletonEdge e ⁻¹' S) := by
  rw [(TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).isClosed_iff S]
  refine ⟨fun ⟨_, h₂⟩ e ↦ ?_, fun h ↦ ⟨isClosed_discrete _, fun e ↦ ?_⟩⟩
  · let e' : (TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).ι := e
    have he := h₂ e'
    have hpre : C.oneSkeletonEdge e ⁻¹' S =
        diskOneHomeomorphI.symm ⁻¹'
          ((TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).cell e' ⁻¹' S) := by
      ext t
      simp only [mem_preimage, C.oneSkeletonEdge_def]
      exact Iff.of_eq (congrArg (· ∈ S) (ConcreteCategory.congr_hom
        (TauCeti.cellAttachmentAttachCells_cell C.edgeAttachingMap e') _).symm)
    rw [hpre]
    exact he.preimage diskOneHomeomorphI.symm.continuous
  · let e' : C.graph.GeomEdge := e
    have hpre : (TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).cell e ⁻¹' S =
        diskOneHomeomorphI ⁻¹' (C.oneSkeletonEdge e' ⁻¹' S) := by
      ext z
      simp only [mem_preimage, C.oneSkeletonEdge_def, Homeomorph.symm_apply_apply]
      exact Iff.of_eq (congrArg (· ∈ S) (ConcreteCategory.congr_hom
        (TauCeti.cellAttachmentAttachCells_cell C.edgeAttachingMap e') z))
    rw [hpre]
    exact (h e').preimage diskOneHomeomorphI.continuous

/-- A subset of `C.Realization` is closed iff its preimage under `C.realizationIncl` and under
every face characteristic map `C.realizationFace f` is closed. -/
theorem realization_isClosed_iff (S : Set C.Realization) :
    IsClosed S ↔
      IsClosed (C.realizationIncl ⁻¹' S) ∧
        ∀ f : C.Face, IsClosed (C.realizationFace f ⁻¹' S) := by
  rw [(TauCeti.cellAttachmentAttachCells C.faceAttachingMap).isClosed_iff S]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, fun f ↦ ?_⟩
    · convert h₁ using 1
      ext x; exact Iff.of_eq (congrArg (· ∈ S) (C.realizationIncl_eq_hom x))
    · let f' : (TauCeti.cellAttachmentAttachCells C.faceAttachingMap).ι := f
      convert h₂ f' using 1
      ext z
      rw [mem_preimage, mem_preimage, C.realizationFace_def]
      exact Iff.of_eq (congrArg (· ∈ S) (ConcreteCategory.congr_hom
        (TauCeti.cellAttachmentAttachCells_cell C.faceAttachingMap f') z).symm)
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, fun f ↦ ?_⟩
    · convert h₁ using 1
      ext x; exact Iff.of_eq (congrArg (· ∈ S) (C.realizationIncl_eq_hom x).symm)
    · let f' : C.Face := f
      convert h₂ f' using 1
      ext z
      rw [mem_preimage, mem_preimage, C.realizationFace_def]
      exact Iff.of_eq (congrArg (· ∈ S) (ConcreteCategory.congr_hom
        (TauCeti.cellAttachmentAttachCells_cell C.faceAttachingMap f') z))

/-- `C.oneSkeletonVert` is injective. -/
theorem oneSkeletonVert_injective : Function.Injective C.oneSkeletonVert := fun u v huv ↦ by
  rw [C.oneSkeletonVert_def, C.oneSkeletonVert_def] at huv
  have hinj := (TauCeti.isClosedEmbedding_cellAttachmentIncl C.edgeAttachingMap).injective huv
  exact congrArg WithTopology.ofTopology hinj

/-- `C.realizationVert` is injective. -/
theorem realizationVert_injective : Function.Injective C.realizationVert :=
  C.isClosedEmbedding_realizationIncl.injective.comp C.oneSkeletonVert_injective

private lemma diskOneHomeomorphI_symm_mem_range_boundary_iff (t : I) :
    diskOneHomeomorphI.symm t ∈ Set.range (TopCat.diskBoundaryInclusion.{0} 1) ↔
      t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    have h := congrArg diskOneHomeomorphI hs
    rw [Homeomorph.apply_symm_apply] at h
    have hs' : s = diskBoundaryOneHomeomorphBool.symm (diskBoundaryOneHomeomorphBool s) :=
      (diskBoundaryOneHomeomorphBool.symm_apply_apply s).symm
    rw [hs'] at h
    cases hsb : diskBoundaryOneHomeomorphBool s
    · rw [hsb, diskOneHomeomorphI_diskBoundaryInclusion_false] at h; exact Or.inl h.symm
    · rw [hsb, diskOneHomeomorphI_diskBoundaryInclusion_true] at h; exact Or.inr h.symm
  · rintro (rfl | rfl)
    · refine ⟨diskBoundaryOneHomeomorphBool.symm false, diskOneHomeomorphI.injective ?_⟩
      simp
    · refine ⟨diskBoundaryOneHomeomorphBool.symm true, diskOneHomeomorphI.injective ?_⟩
      simp

/-- An interior point `t ≠ 0, 1` of a 1-cell `C.oneSkeletonEdge e` is not a vertex. -/
theorem oneSkeletonEdge_ne_vert {e : C.graph.GeomEdge} {t : I} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (v : C.graph.V) : C.oneSkeletonEdge e t ≠ C.oneSkeletonVert v := by
  intro h
  have hmem : C.oneSkeletonEdge e t ∈ Set.range (TauCeti.cellAttachmentIncl C.edgeAttachingMap) :=
    ⟨WithTopology.toTopology ⊥ v, (C.oneSkeletonVert_def v).symm.trans h.symm⟩
  let c := TauCeti.cellAttachmentAttachCells C.edgeAttachingMap
  have hnot : diskOneHomeomorphI.symm t ∈ (Set.range (TopCat.diskBoundaryInclusion.{0} 1))ᶜ := by
    rw [mem_compl_iff, diskOneHomeomorphI_symm_mem_range_boundary_iff]
    exact fun h' ↦ h'.elim ht0 ht1
  have hnotmem : C.oneSkeletonEdge e t ∈
      (Set.range (TauCeti.cellAttachmentIncl C.edgeAttachingMap))ᶜ := by
    rw [c.compl_range_eq_iUnion_image_cell]
    exact mem_iUnion.mpr ⟨(e : c.ι), diskOneHomeomorphI.symm t, hnot, by
      rw [C.oneSkeletonEdge_def]
      exact ConcreteCategory.congr_hom
        (TauCeti.cellAttachmentAttachCells_cell C.edgeAttachingMap e) _⟩
  exact hnotmem hmem

/-- Two interior points of 1-cells coincide iff they belong to the same geometric edge at the same
parameter. -/
theorem oneSkeletonEdge_eq_of_interior {e₁ e₂ : C.graph.GeomEdge} {t₁ t₂ : I}
    (ht₁0 : t₁ ≠ 0) (ht₁1 : t₁ ≠ 1) (ht₂0 : t₂ ≠ 0) (ht₂1 : t₂ ≠ 1)
    (h : C.oneSkeletonEdge e₁ t₁ = C.oneSkeletonEdge e₂ t₂) : e₁ = e₂ ∧ t₁ = t₂ := by
  let c := TauCeti.cellAttachmentAttachCells C.edgeAttachingMap
  have hnot₁ : diskOneHomeomorphI.symm t₁ ∈ (Set.range (TopCat.diskBoundaryInclusion.{0} 1))ᶜ := by
    rw [mem_compl_iff, diskOneHomeomorphI_symm_mem_range_boundary_iff]
    exact fun h' ↦ h'.elim ht₁0 ht₁1
  have hnot₂ : diskOneHomeomorphI.symm t₂ ∈ (Set.range (TopCat.diskBoundaryInclusion.{0} 1))ᶜ := by
    rw [mem_compl_iff, diskOneHomeomorphI_symm_mem_range_boundary_iff]
    exact fun h' ↦ h'.elim ht₂0 ht₂1
  have heq_cell : c.cell (e₁ : c.ι) (diskOneHomeomorphI.symm t₁) =
      c.cell (e₂ : c.ι) (diskOneHomeomorphI.symm t₂) := by
    rw [ConcreteCategory.congr_hom (TauCeti.cellAttachmentAttachCells_cell _ e₁),
      ConcreteCategory.congr_hom (TauCeti.cellAttachmentAttachCells_cell _ e₂),
      ← C.oneSkeletonEdge_def, ← C.oneSkeletonEdge_def, h]
  have he : e₁ = e₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (c.disjoint_image_cell (i := (e₁ : c.ι)) (j := (e₂ : c.ι)) hne)
      ⟨_, hnot₁, rfl⟩ ⟨_, hnot₂, heq_cell.symm⟩
  subst he
  have hopen := c.isOpenEmbedding_domRestrict_cell
    (fun _ ↦ (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion 1).isClosed_range) (e₁ : c.ι)
  have hsub : (⟨diskOneHomeomorphI.symm t₁, hnot₁⟩ :
      ↑(Set.range (TopCat.diskBoundaryInclusion.{0} 1))ᶜ) = ⟨diskOneHomeomorphI.symm t₂, hnot₂⟩ :=
    hopen.injective heq_cell
  exact ⟨rfl, diskOneHomeomorphI.symm.injective (congrArg Subtype.val hsub)⟩

/-- An interior point `z ∉ range (diskBoundaryInclusion 2)` of a face `C.realizationFace f` does
not lie in `C.OneSkeleton`. -/
theorem realizationFace_ne_incl {f : C.Face} {z : TopCat.disk.{0} 2}
    (hz : z ∉ Set.range (TopCat.diskBoundaryInclusion.{0} 2)) (y : C.OneSkeleton) :
    C.realizationFace f z ≠ C.realizationIncl y := by
  intro h
  have hmem : C.realizationFace f z ∈ Set.range (TauCeti.cellAttachmentIncl C.faceAttachingMap) :=
    ⟨y, (C.realizationIncl_eq_hom y).symm.trans h.symm⟩
  let c := TauCeti.cellAttachmentAttachCells C.faceAttachingMap
  have hnotmem : C.realizationFace f z ∈
      (Set.range (TauCeti.cellAttachmentIncl C.faceAttachingMap))ᶜ := by
    rw [c.compl_range_eq_iUnion_image_cell]
    exact mem_iUnion.mpr ⟨(f : c.ι), z, hz, by
      rw [C.realizationFace_def]
      exact ConcreteCategory.congr_hom (TauCeti.cellAttachmentAttachCells_cell _ f) z⟩
  exact hnotmem hmem

/-- Two interior points of face 2-cells coincide iff they lie on the same face at the same disk
point. -/
theorem realizationFace_eq_of_interior {f₁ f₂ : C.Face} {z₁ z₂ : TopCat.disk.{0} 2}
    (hz₁ : z₁ ∉ Set.range (TopCat.diskBoundaryInclusion.{0} 2))
    (hz₂ : z₂ ∉ Set.range (TopCat.diskBoundaryInclusion.{0} 2))
    (h : C.realizationFace f₁ z₁ = C.realizationFace f₂ z₂) : f₁ = f₂ ∧ z₁ = z₂ := by
  let c := TauCeti.cellAttachmentAttachCells C.faceAttachingMap
  have heq_cell : c.cell (f₁ : c.ι) z₁ = c.cell (f₂ : c.ι) z₂ := by
    rw [ConcreteCategory.congr_hom (TauCeti.cellAttachmentAttachCells_cell _ f₁),
      ConcreteCategory.congr_hom (TauCeti.cellAttachmentAttachCells_cell _ f₂)]
    exact h
  have hf : f₁ = f₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (c.disjoint_image_cell (i := (f₁ : c.ι)) (j := (f₂ : c.ι)) hne)
      ⟨_, hz₁, rfl⟩ ⟨_, hz₂, heq_cell.symm⟩
  subst hf
  have hopen := c.isOpenEmbedding_domRestrict_cell
    (fun _ ↦ (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion 2).isClosed_range) (f₁ : c.ι)
  exact ⟨rfl, congrArg Subtype.val
    (hopen.injective (a₁ := ⟨z₁, hz₁⟩) (a₂ := ⟨z₂, hz₂⟩) heq_cell)⟩

/-- For every 1-cell `i` of `C.Realization`, its characteristic map factors through
`C.realizationIncl ∘ C.oneSkeletonEdge (C.cellOneEquivRealization i)` via
`diskHomeomorphClosedBall`. -/
theorem map_cellOne_realization (i : Topology.RelCWComplex.cell (univ : Set C.Realization) 1)
    (x : Metric.closedBall (0 : Fin 1 → ℝ) 1) :
    Topology.RelCWComplex.map (C := (univ : Set C.Realization)) 1 i x =
      C.realizationIncl (C.oneSkeletonEdge (C.cellOneEquivRealization i)
        (diskOneHomeomorphI ((TauCeti.diskHomeomorphClosedBall.{0} 1).symm x))) := by
  let c₂ := (TauCeti.cellAttachmentAttachCells C.faceAttachingMap).toRelativeCWComplex
  let c₁ := (TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).toRelativeCWComplex
  have h1 : ∀ j : Topology.RelCWComplex.cell (univ : Set C.OneSkeleton) 1,
      Topology.RelCWComplex.map (C := (univ : Set C.OneSkeleton)) 1 j x =
        C.oneSkeletonEdge (C.cellOneEquivOneSkeleton j)
          (diskOneHomeomorphI ((TauCeti.diskHomeomorphClosedBall.{0} 1).symm x)) := by
    intro j
    have hE1 : IsEmpty (Topology.RelCWComplex.cell (univ : Set C.VertSpace) 1) :=
      C.isEmpty_cell_vertSpace le_rfl
    let eq₁ := c₁.cwComplexTransCellEquiv (N := 1) (fun _ h ↦ C.isEmpty_cell_vertSpace h)
      (fun _ h ↦ C.isEmpty_attachCells_edge h) 1
    cases h : eq₁ j with
    | inl a => exact hE1.elim a
    | inr k =>
      have hj : j = eq₁.symm (Sum.inr k) := (eq₁.symm_apply_eq.mpr h.symm).symm
      rw [hj, c₁.map_cwComplexTransCellEquiv_symm_inr]
      let e' : C.graph.GeomEdge :=
        (TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).toRelativeCWComplexAttachCellsEquiv k
      have hcell1 : C.cellOneEquivOneSkeleton (eq₁.symm (Sum.inr k)) = e' := by
        dsimp only [cellOneEquivOneSkeleton, Equiv.trans_apply]
        let ceq := (TauCeti.cellAttachmentAttachCells
          C.edgeAttachingMap).toRelativeCWComplexAttachCellsEquiv
        change (Equiv.emptySum _ _ |>.trans ceq) (eq₁ (eq₁.symm (Sum.inr k))) = e'
        rw [Equiv.apply_symm_apply]; rfl
      rw [hcell1, C.oneSkeletonEdge_def e', Homeomorph.symm_apply_apply]
      have hι :=
        (TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).toRelativeCWComplex_cells_ι k
      exact (ConcreteCategory.congr_hom hι _).trans
        (ConcreteCategory.congr_hom
          (TauCeti.cellAttachmentAttachCells_cell C.edgeAttachingMap e') _)
  have hE₂ : IsEmpty (c₂.attachCells 1 (not_isMax 1)).ι := C.isEmpty_attachCells_face (by omega)
  let eq₂ := c₂.cwComplexTransCellEquiv (N := 2) (fun _ h ↦ C.isEmpty_cell_oneSkeleton h)
    (fun _ h ↦ C.isEmpty_attachCells_face h) 1
  cases h : eq₂ i with
  | inr b => exact hE₂.elim b
  | inl j =>
    have hi : i = eq₂.symm (Sum.inl j) := (eq₂.symm_apply_eq.mpr h.symm).symm
    rw [hi, c₂.coe_map_cwComplexTransCellEquiv_symm_inl]
    have hcell2 : C.cellOneEquivRealization (eq₂.symm (Sum.inl j)) =
        C.cellOneEquivOneSkeleton j := by
      dsimp only [cellOneEquivRealization, Equiv.trans_apply]
      change C.cellOneEquivOneSkeleton ((Equiv.sumEmpty _ _) (eq₂ (eq₂.symm (Sum.inl j)))) = _
      rw [Equiv.apply_symm_apply]; rfl
    rw [hcell2, ← h1 j, C.realizationIncl_eq_hom]; rfl

/-- For every 2-cell `i` of `C.Realization`, its characteristic map factors through
`C.realizationFace (C.cellTwoEquivRealization i)` via `diskHomeomorphClosedBall`. -/
theorem map_cellTwo_realization (i : Topology.RelCWComplex.cell (univ : Set C.Realization) 2)
    (x : Metric.closedBall (0 : Fin 2 → ℝ) 1) :
    Topology.RelCWComplex.map (C := (univ : Set C.Realization)) 2 i x =
      C.realizationFace (C.cellTwoEquivRealization i)
        ((TauCeti.diskHomeomorphClosedBall.{0} 2).symm x) := by
  let c₂ := (TauCeti.cellAttachmentAttachCells C.faceAttachingMap).toRelativeCWComplex
  have hE₂ : IsEmpty (Topology.RelCWComplex.cell (univ : Set C.OneSkeleton) 2) :=
    C.isEmpty_cell_oneSkeleton le_rfl
  let eq₂ := c₂.cwComplexTransCellEquiv (N := 2) (fun _ h ↦ C.isEmpty_cell_oneSkeleton h)
    (fun _ h ↦ C.isEmpty_attachCells_face h) 2
  cases h : eq₂ i with
  | inl a => exact hE₂.elim a
  | inr k =>
    have hi : i = eq₂.symm (Sum.inr k) := (eq₂.symm_apply_eq.mpr h.symm).symm
    rw [hi, c₂.map_cwComplexTransCellEquiv_symm_inr]
    let f' : C.Face :=
      (TauCeti.cellAttachmentAttachCells C.faceAttachingMap).toRelativeCWComplexAttachCellsEquiv k
    have hcell2 : C.cellTwoEquivRealization (eq₂.symm (Sum.inr k)) = f' := by
      dsimp only [cellTwoEquivRealization, Equiv.trans_apply]
      change (Equiv.emptySum _ _ |>.trans
        (TauCeti.cellAttachmentAttachCells C.faceAttachingMap).toRelativeCWComplexAttachCellsEquiv)
        (eq₂ (eq₂.symm (Sum.inr k))) = f'
      rw [Equiv.apply_symm_apply]; rfl
    rw [hcell2, C.realizationFace_def f']
    have hι :=
      (TauCeti.cellAttachmentAttachCells C.faceAttachingMap).toRelativeCWComplex_cells_ι k
    exact (ConcreteCategory.congr_hom hι _).trans
      (ConcreteCategory.congr_hom
        (TauCeti.cellAttachmentAttachCells_cell C.faceAttachingMap f') _)

end RealizationDef

end TauCeti.PolygonalComplex
