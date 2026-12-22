module

public import PaperLib.Combinatorics.PolygonalComplex.Realization.Base
public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane

import PaperLib.AlgebraicTopology.FundamentalGroup.Retract
import TauCeti.Combinatorics.Graph.Serre.SpanningTree
import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.CWComplex.Abstract.OpenCell
import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression
import TauCeti.Topology.Homotopy.Quotient

/-!
# Fundamental Group Isomorphism and Simple Connectivity of Polygonal Realizations

This module proves that for any path-connected polygonal complex `C`, its 1-skeleton
`C.OneSkeleton` and 2-dimensional realization `C.Realization` are path-connected, establishes the
universal property `exists_mapOfEq_comp_toTopFundamentalGroup` and injectivity of
`toTopFundamentalGroup` via `K(π₁, 1)`, proves surjectivity via skeletal compression and
spanning-tree collapse onto a wedge of circles, and deduces the canonical group isomorphism
`C.FundamentalGroup v₀ ≃* FundamentalGroup C.Realization (C.realizationVert v₀)` together with
`SimplyConnectedSpace C.Realization` when `C.IsSimplyConnected`.

## Main declarations

- `oneSkeleton_mem_or_exists_edge`, `realization_mem_or_exists_face`,
  `pathConnectedSpace_oneSkeleton`, `pathConnectedSpace_realization`.
- `faceBoundaryPath_map_realizationIncl_homotopic_refl`,
  `serrePathToTopPath_map_homotopic_of_pathHomotopic`, `toTopFundamentalGroup`.
- `exists_mapOfEq_comp_toTopFundamentalGroup`, `toTopFundamentalGroup_injective`,
  `surjective_map_realizationIncl`, `exists_serrePathToTopPath_homotopic_of_loop`,
  `toTopFundamentalGroup_surjective`, `fundamentalGroupRealizationEquiv`,
  `simplyConnectedSpace_realization_of_isSimplyConnected`.

## References

* Natalia S. Dergacheva, Anton A. Klyachko, *Forester's lattices and small non-Leighton
  complexes*, arXiv:2407.06680 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology unitInterval
open scoped ContinuousMap

namespace TauCeti.PolygonalComplex


/-! ### 3. Fundamental Group Isomorphism and Simple Connectivity -/

section FundamentalGroupIso

variable (C : PolygonalComplex.{0, 0, 0})

/-- Every point of `C.OneSkeleton` is either a vertex or lies on a geometric edge. -/
theorem oneSkeleton_mem_or_exists_edge (x : C.OneSkeleton) :
    (∃ v : C.graph.V, x = C.oneSkeletonVert v) ∨
      ∃ (e : C.graph.GeomEdge) (t : I), x = C.oneSkeletonEdge e t := by
  by_cases hx : x ∈ Set.range (TauCeti.cellAttachmentIncl C.edgeAttachingMap)
  · obtain ⟨v, rfl⟩ := hx
    exact Or.inl ⟨WithTopology.ofTopology v, (C.oneSkeletonVert_def _).symm⟩
  · have hmem : x ∈ (Set.range (TauCeti.cellAttachmentIncl C.edgeAttachingMap))ᶜ := hx
    rw [(TauCeti.cellAttachmentAttachCells C.edgeAttachingMap).compl_range_eq_iUnion_image_cell]
      at hmem
    obtain ⟨e, z, -, rfl⟩ := mem_iUnion.mp hmem
    let e' : C.graph.GeomEdge := e
    refine Or.inr ⟨e', diskOneHomeomorphI z, ?_⟩
    rw [C.oneSkeletonEdge_def e' (diskOneHomeomorphI z), Homeomorph.symm_apply_apply]
    exact ConcreteCategory.congr_hom
      (TauCeti.cellAttachmentAttachCells_cell C.edgeAttachingMap e') z

/-- Every point of `C.Realization` lies either in `C.OneSkeleton` or in some face 2-disk. -/
theorem realization_mem_or_exists_face (x : C.Realization) :
    (∃ y : C.OneSkeleton, x = C.realizationIncl y) ∨
      ∃ (f : C.Face) (z : TopCat.disk.{0} 2), x = C.realizationFace f z := by
  by_cases hx : x ∈ Set.range (TauCeti.cellAttachmentIncl C.faceAttachingMap)
  · obtain ⟨y, rfl⟩ := hx; exact Or.inl ⟨y, (C.realizationIncl_eq_hom y).symm⟩
  · have hmem : x ∈ (Set.range (TauCeti.cellAttachmentIncl C.faceAttachingMap))ᶜ := hx
    rw [(TauCeti.cellAttachmentAttachCells C.faceAttachingMap).compl_range_eq_iUnion_image_cell]
      at hmem
    obtain ⟨f, z, -, rfl⟩ := mem_iUnion.mp hmem
    let f' : C.Face := f
    refine Or.inr ⟨f', z, ?_⟩
    rw [C.realizationFace_def f']
    exact ConcreteCategory.congr_hom
      (TauCeti.cellAttachmentAttachCells_cell C.faceAttachingMap f') z

/-- When `C.IsPathConnected`, `C.OneSkeleton` is path-connected. -/
theorem pathConnectedSpace_oneSkeleton (hC : C.IsPathConnected) :
    PathConnectedSpace C.OneSkeleton := by
  obtain ⟨v₀⟩ := hC.1
  have hjoin : ∀ x : C.OneSkeleton, Joined (C.oneSkeletonVert v₀) x := fun x ↦ by
    rcases C.oneSkeleton_mem_or_exists_edge x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · exact ⟨C.serrePathToTopPath (hC.2 v₀ v).some⟩
    · let seg : Path (C.oneSkeletonVert (C.graph.src (C.geomEdgeRep e))) (C.oneSkeletonEdge e t) :=
        { toFun s := C.oneSkeletonEdge e ⟨s.val * t.val, mul_nonneg s.property.1 t.property.1,
            by nlinarith [s.property.1, s.property.2, t.property.1, t.property.2]⟩
          continuous_toFun := (C.oneSkeletonEdge e).continuous.comp
            (Continuous.subtype_mk (by fun_prop) _)
          source' := by simp
          target' := by simp }
      exact ⟨(C.serrePathToTopPath (hC.2 v₀ _).some).trans seg⟩
  exact ⟨⟨C.oneSkeletonVert v₀⟩, fun a b ↦ (hjoin a).symm.trans (hjoin b)⟩

/-- When `C.IsPathConnected`, `C.Realization` is path-connected. -/
theorem pathConnectedSpace_realization (hC : C.IsPathConnected) :
    PathConnectedSpace C.Realization := by
  have : PathConnectedSpace C.OneSkeleton := C.pathConnectedSpace_oneSkeleton hC
  obtain ⟨v₀⟩ := hC.1
  have hjoin : ∀ x : C.Realization, Joined (C.realizationVert v₀) x := fun x ↦ by
    rcases C.realization_mem_or_exists_face x with ⟨y, rfl⟩ | ⟨f, z, rfl⟩
    · exact (PathConnectedSpace.joined (C.oneSkeletonVert v₀) y).map C.realizationIncl.continuous
    · obtain ⟨⟨r, w⟩, rfl⟩ := diskTwoPolar_surjective z
      let rad : Path (C.realizationFace f (diskTwoPolar 1 w))
          (C.realizationFace f (diskTwoPolar r w)) :=
        { toFun s := C.realizationFace f (diskTwoPolar (Set.Icc.convexComb 1 r s) w)
          continuous_toFun := (C.realizationFace f).continuous.comp
            (continuous_diskTwoPolar.comp ((by fun_prop : Continuous fun s : I ↦
              Set.Icc.convexComb (1 : I) r s).prodMk continuous_const))
          source' := by simp
          target' := by simp }
      obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective w
      have hbdry : C.realizationFace f (diskTwoPolar 1 (TauCeti.unitToCircle t)) =
          C.realizationIncl (C.faceBoundaryPath f t) := C.realizationFace_polar_one f t
      exact ((PathConnectedSpace.joined (C.oneSkeletonVert v₀) (C.faceBoundaryPath f t)).map
        C.realizationIncl.continuous).trans (hbdry ▸ ⟨rad⟩)
  exact ⟨⟨C.realizationVert v₀⟩, fun a b ↦ (hjoin a).symm.trans (hjoin b)⟩

/-- Concatenating Serre paths gives a path homotopic to the concatenation of their topological
realizations. -/
theorem serrePathToTopPath_comp {u v w : C.graph.V}
    (p : C.graph.Path u v) (q : C.graph.Path v w) :
    (C.serrePathToTopPath (p.comp q)).Homotopic
      ((C.serrePathToTopPath p).trans (C.serrePathToTopPath q)) := by
  induction q with
  | nil =>
    rw [Quiver.Path.comp_nil, C.serrePathToTopPath_nil]
    exact (Path.Homotopic.trans_refl (C.serrePathToTopPath p)).symm
  | cons q e ih =>
    rw [Quiver.Path.comp_cons, C.serrePathToTopPath_cons, C.serrePathToTopPath_cons]
    exact (Path.Homotopic.hcomp ih (Path.Homotopic.refl
      ((C.dartPathTop e.val).cast (congrArg C.oneSkeletonVert e.property.1.symm)
        (congrArg C.oneSkeletonVert e.property.2.symm)))).trans (Path.Homotopic.trans_assoc _ _ _)

/-- In `C.Realization`, the boundary path of every face `f` is null-homotopic relative to its
basepoint. -/
theorem faceBoundaryPath_map_realizationIncl_homotopic_refl (f : C.Face) :
    ((C.faceBoundaryPath f).map C.realizationIncl.continuous).Homotopic
      (Path.refl (C.realizationVert (C.faceBase f))) := by
  let convDisk (s t : I) : TopCat.disk.{0} 2 :=
    diskTwoHomeomorphComplexClosedBall.symm
      ⟨(1 - (s : ℝ)) • (TauCeti.unitToCircle t : ℂ) + (s : ℝ) • (1 : ℂ), by
        rw [mem_closedBall_zero_iff]
        calc ‖(1 - (s : ℝ)) • (TauCeti.unitToCircle t : ℂ) + (s : ℝ) • (1 : ℂ)‖
            ≤ ‖(1 - (s : ℝ)) • (TauCeti.unitToCircle t : ℂ)‖ + ‖(s : ℝ) • (1 : ℂ)‖ :=
              norm_add_le _ _
          _ = (1 - (s : ℝ)) + (s : ℝ) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr s.property.2),
                Real.norm_of_nonneg s.property.1, Circle.norm_coe, norm_one, mul_one, mul_one]
          _ = 1 := by ring⟩
  have hconv_cont : Continuous fun st : I × I ↦ convDisk st.1 st.2 :=
    diskTwoHomeomorphComplexClosedBall.symm.continuous.comp (Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_subtypeVal.comp (TauCeti.unitToCircle.continuous.comp continuous_snd))).add
        ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)) _)
  have hconv_zero (t : I) : convDisk 0 t = diskTwoPolar 1 (TauCeti.unitToCircle t) := by
    apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
    rw [coe_diskTwoHomeomorphComplexClosedBall_polar]; simp [convDisk]
  have hconv_one (t : I) : convDisk 1 t = diskTwoPolar 1 (TauCeti.unitToCircle 0) := by
    apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
    rw [coe_diskTwoHomeomorphComplexClosedBall_polar]; simp [convDisk]
  have hconv_t0 (s : I) : convDisk s 0 = diskTwoPolar 1 (TauCeti.unitToCircle 0) := by
    apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
    rw [coe_diskTwoHomeomorphComplexClosedBall_polar]; simp [convDisk]
  have hconv_t1 (s : I) : convDisk s 1 = diskTwoPolar 1 (TauCeti.unitToCircle 0) := by
    apply diskTwoHomeomorphComplexClosedBall.injective; apply Subtype.ext
    rw [coe_diskTwoHomeomorphComplexClosedBall_polar]; simp [convDisk]
  refine ⟨{ toFun st := C.realizationFace f (convDisk st.1 st.2)
            continuous_toFun := (C.realizationFace f).continuous.comp hconv_cont
            map_zero_left t := by
              change C.realizationFace f (convDisk 0 t) = _
              rw [hconv_zero, C.realizationFace_polar_one]; rfl
            map_one_left t := by
              change C.realizationFace f (convDisk 1 t) = _
              rw [hconv_one, C.realizationFace_polar_one, (C.faceBoundaryPath f).source]; rfl
            prop' s t ht := by
              rcases ht with rfl | rfl
              · change C.realizationFace f (convDisk s 0) = _
                rw [hconv_t0, C.realizationFace_polar_one, (C.faceBoundaryPath f).source]
                exact (congrArg C.realizationIncl (C.faceBoundaryPath f).source).symm
              · change C.realizationFace f (convDisk s 1) = _
                rw [hconv_t1, C.realizationFace_polar_one, (C.faceBoundaryPath f).source]
                exact (congrArg C.realizationIncl (C.faceBoundaryPath f).target).symm }⟩

/-- Combinatorially homotopic paths in `C` map to homotopic topological paths in `C.Realization`. -/
theorem serrePathToTopPath_map_homotopic_of_pathHomotopic {u v : C.graph.V}
    {p q : C.graph.Path u v} (h : C.PathHomotopic p q) :
    ((C.serrePathToTopPath p).map C.realizationIncl.continuous).Homotopic
      ((C.serrePathToTopPath q).map C.realizationIncl.continuous) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cancel_backtrack p e q =>
    have hcomp₁ := (C.serrePathToTopPath_comp ((p.cons e).cons (Quiver.reverse e)) q).map
      C.realizationIncl
    have hcomp₂ := (C.serrePathToTopPath_comp p q).map C.realizationIncl
    refine hcomp₁.trans (Path.Homotopic.trans ?_ hcomp₂.symm)
    rw [Path.map_trans, Path.map_trans]
    refine Path.Homotopic.hcomp ?_ (Path.Homotopic.refl _)
    rw [C.serrePathToTopPath_cons, C.serrePathToTopPath_cons, Path.map_trans, Path.map_trans]
    have hrev : (((C.dartPathTop (Quiver.reverse e).val).cast
        (congrArg C.oneSkeletonVert (Quiver.reverse e).property.1.symm)
        (congrArg C.oneSkeletonVert (Quiver.reverse e).property.2.symm)).map
        C.realizationIncl.continuous) =
        (((C.dartPathTop e.val).cast
          (congrArg C.oneSkeletonVert e.property.1.symm)
          (congrArg C.oneSkeletonVert e.property.2.symm)).map
          C.realizationIncl.continuous).symm := by
      ext t
      have hr := congrFun (congrArg DFunLike.coe (C.dartPathTop_rev e.val)) t
      simp only [Path.map_coe, Path.cast_coe, Path.symm_apply, Function.comp_apply] at hr ⊢
      rw [C.graph.reverse_val]
      exact congrArg C.realizationIncl hr
    rw [hrev]
    exact (Path.Homotopic.trans_assoc _ _ _).trans
      ((Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_symm _)).trans
        (Path.Homotopic.trans_refl _))
  | cancel_face f p q =>
    have h1 := (C.serrePathToTopPath_comp (p.comp (C.faceBoundary f)) q).map C.realizationIncl
    have h2 := (C.serrePathToTopPath_comp p (C.faceBoundary f)).map C.realizationIncl
    have h3 := (C.serrePathToTopPath_comp p q).map C.realizationIncl
    have hf : ((C.serrePathToTopPath (C.faceBoundary f)).map C.realizationIncl.continuous).Homotopic
        (Path.refl (C.realizationVert (C.faceBase f))) :=
      ((C.faceBoundaryPath_homotopic_serrePathToTopPath f).symm.map C.realizationIncl).trans
        (C.faceBoundaryPath_map_realizationIncl_homotopic_refl f)
    refine h1.trans (Path.Homotopic.trans ?_ h3.symm)
    rw [Path.map_trans, Path.map_trans]
    refine Path.Homotopic.hcomp ?_ (Path.Homotopic.refl _)
    refine h2.trans ?_
    rw [Path.map_trans]
    exact (Path.Homotopic.hcomp (Path.Homotopic.refl _) hf).trans (Path.Homotopic.trans_refl _)

/-- Canonical group homomorphism from the combinatorial fundamental group `C.FundamentalGroup v₀`
to the topological fundamental group `_root_.FundamentalGroup C.Realization (C.realizationVert v₀)`.
Note: because Mathlib's `FundamentalGroup` multiplies loops in reverse order
(`γ₁ * γ₂ = γ₂.trans γ₁`), we send `[p]` to `[serrePathToTopPath p.reverse]`. -/
def toTopFundamentalGroup (v₀ : C.graph.V) :
    C.FundamentalGroup v₀ →* _root_.FundamentalGroup C.Realization (C.realizationVert v₀) where
  toFun := Quotient.lift
    (fun p ↦ _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((C.serrePathToTopPath p.reverse).map C.realizationIncl.continuous)))
    fun _ _ h ↦ congrArg _root_.FundamentalGroup.fromPath
      (Quotient.sound (C.serrePathToTopPath_map_homotopic_of_pathHomotopic h.reverse))
  map_one' := by
    change _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((C.serrePathToTopPath (.nil : C.graph.Path v₀ v₀).reverse).map
        C.realizationIncl.continuous)) = 1
    have hnil : (.nil : C.graph.Path v₀ v₀).reverse = .nil := rfl
    rw [hnil, C.serrePathToTopPath_nil]
    have hrefl : (Path.refl (C.oneSkeletonVert v₀)).map C.realizationIncl.continuous =
        Path.refl (C.realizationVert v₀) := by ext; rfl
    rw [hrefl]; rfl
  map_mul' a b := by
    induction a using Quotient.ind with | _ p =>
    induction b using Quotient.ind with | _ q =>
    change _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((C.serrePathToTopPath (p.comp q).reverse).map C.realizationIncl.continuous)) =
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((C.serrePathToTopPath p.reverse).map C.realizationIncl.continuous)) *
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((C.serrePathToTopPath q.reverse).map C.realizationIncl.continuous))
    rw [Quiver.Path.reverse_comp, _root_.FundamentalGroup.mul_def]
    refine congrArg _root_.FundamentalGroup.fromPath (Quotient.sound ?_)
    have h := (C.serrePathToTopPath_comp q.reverse p.reverse).map C.realizationIncl
    rwa [Path.map_trans] at h

@[simp]
theorem toTopFundamentalGroup_mk (v₀ : C.graph.V) (p : C.graph.Path v₀ v₀) :
    C.toTopFundamentalGroup v₀ (PathClass.mk p) =
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((C.serrePathToTopPath p.reverse).map C.realizationIncl.continuous)) := by
  unfold toTopFundamentalGroup
  rfl

/-- **Universal property of `C.Realization` on fundamental groups**: for any connected polygonal
complex `C`, base vertex `v₀`, pointed space `(Z, z₀)`, and group homomorphism
`ψ : C.FundamentalGroup v₀ →* _root_.FundamentalGroup Z z₀`, there exists a based continuous map
`f : C(C.Realization, Z)` with `f (C.realizationVert v₀) = z₀` realizing `ψ` on `π₁`. -/
theorem exists_mapOfEq_comp_toTopFundamentalGroup (hC : C.IsPathConnected) (v₀ : C.graph.V)
    {Z : Type} [TopologicalSpace Z] {z₀ : Z}
    (ψ : C.FundamentalGroup v₀ →* _root_.FundamentalGroup Z z₀) :
    ∃ (f : C(C.Realization, Z)) (hf : f (C.realizationVert v₀) = z₀),
      (_root_.FundamentalGroup.mapOfEq f hf).comp (C.toTopFundamentalGroup v₀) = ψ := by
  have hconn : C.graph.Connected := C.isPathConnected_iff_connected.mp hC
  obtain ⟨T⟩ := C.graph.exists_spanningTree hconn
  let baseClass (d : C.graph.E) : C.FundamentalGroup v₀ :=
    PathClass.mk (((T.path v₀ (C.graph.src d)).cons (C.graph.dart d)).comp
      (T.path (C.graph.tgt d) v₀))
  have hbase_rev (d : C.graph.E) : baseClass (C.graph.rev d) = (baseClass d)⁻¹ := by
    change PathClass.mk _ = (PathClass.mk _)⁻¹
    rw [fundamentalGroup_inv_mk, Quiver.Path.reverse_comp, Quiver.Path.reverse,
      T.reverse_path, T.reverse_path]
    have h1 : (Quiver.reverse (C.graph.dart d)).toPath =
        (C.graph.dart (C.graph.rev d)).toPath.cast (C.graph.src_rev d) (C.graph.tgt_rev d) := by
      apply serrePath_eq_of_darts_eq
      simp [SerreGraph.Path.darts_cast, SerreGraph.Path.darts_toPath]
    have hcast : ∀ {a b a' b' : C.graph.V} (p : C.graph.Path a b) (ha : a = a') (hb : b = b'),
        PathClass.mk (C := C) (((T.path v₀ a').comp (p.cast ha hb)).comp (T.path b' v₀)) =
        PathClass.mk (C := C) (((T.path v₀ a).comp p).comp (T.path b v₀)) := by
      intro _ _ _ _ p ha hb; subst ha hb; rfl
    have hcomp_cons : ((T.path v₀ (C.graph.src (C.graph.rev d))).cons
        (C.graph.dart (C.graph.rev d))).comp (T.path (C.graph.tgt (C.graph.rev d)) v₀) =
        ((T.path v₀ (C.graph.src (C.graph.rev d))).comp
          (C.graph.dart (C.graph.rev d)).toPath).comp
          (T.path (C.graph.tgt (C.graph.rev d)) v₀) := by
      rw [Quiver.Path.comp_toPath_eq_cons]
    rw [hcomp_cons, ← hcast _ (C.graph.src_rev d) (C.graph.tgt_rev d), ← h1,
      ← Quiver.Path.comp_assoc]
  let loopRep (e : C.graph.GeomEdge) : Path z₀ z₀ :=
    Quotient.out (_root_.FundamentalGroup.toPath (ψ (baseClass (C.geomEdgeRep e)))⁻¹)
  have hloopRep (e : C.graph.GeomEdge) :
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopRep e)) =
        (ψ (baseClass (C.geomEdgeRep e)))⁻¹ :=
    _root_.FundamentalGroup.fromPath_mk_out _
  let fE (d : C.graph.E) : Path z₀ z₀ := by
    classical
    exact if d = C.geomEdgeRep (C.graph.toGeomEdge d) then
      loopRep (C.graph.toGeomEdge d)
    else
      (loopRep (C.graph.toGeomEdge d)).symm
  have hfE_rev (d : C.graph.E) (t : I) : fE (C.graph.rev d) t = fE d (unitInterval.symm t) := by
    classical
    simp only [fE, C.graph.toGeomEdge_rev]
    set e := C.graph.toGeomEdge d
    rcases C.dart_eq_geomEdgeRep_or_rev d with hd | hd
    · rw [ite_eq_right (by rw [hd]; exact C.graph.rev_ne _), ite_eq_left hd]; rfl
    · rw [ite_eq_left (by rw [hd, C.graph.rev_rev]),
        ite_eq_right (by rw [hd]; exact C.graph.rev_ne _)]
      simp [Path.symm_apply]
  have hfE_class (d : C.graph.E) :
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fE d)) =
        (ψ (baseClass d))⁻¹ := by
    classical
    simp only [fE]
    set e := C.graph.toGeomEdge d
    rcases C.dart_eq_geomEdgeRep_or_rev d with hd | hd
    · rw [ite_eq_left hd, hloopRep, ← hd]
    · rw [ite_eq_right (by rw [hd]; exact C.graph.rev_ne _),
        show _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopRep e).symm) =
          (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopRep e)))⁻¹ from by
            rw [_root_.FundamentalGroup.inv_def]; rfl,
        hloopRep, inv_inv, hd, hbase_rev, map_inv, inv_inv]
  let f₁ : C(C.OneSkeleton, Z) := C.oneSkeletonLift (fun _ ↦ z₀) fE hfE_rev
  have hf₁v (u : C.graph.V) : f₁ (C.oneSkeletonVert u) = z₀ :=
    C.oneSkeletonLift_vert (fun _ ↦ z₀) fE hfE_rev u
  have hpath_eval : ∀ {u v : C.graph.V} (p : C.graph.Path u v),
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((C.serrePathToTopPath p).map f₁.continuous).cast (hf₁v u).symm (hf₁v v).symm)) =
      (ψ (PathClass.mk (((T.path v₀ u).comp p).comp (T.path v v₀))))⁻¹ := by
    intro u v p
    induction p with
    | nil =>
      have h1 : (((C.serrePathToTopPath (.nil : C.graph.Path u u)).map f₁.continuous).cast
          (hf₁v u).symm (hf₁v u).symm) = Path.refl z₀ := by
        ext t; simp [C.serrePathToTopPath_nil, hf₁v u]
      rw [h1]
      have hnil : PathClass.mk (C := C) (((T.path v₀ u).comp .nil).comp (T.path u v₀)) = 1 := by
        rw [Quiver.Path.comp_nil, ← T.reverse_path v₀ u]
        exact Quotient.sound (PathHomotopic.comp_reverse_self _)
      rw [hnil, map_one, inv_one]; rfl
    | @cons b c p e ih =>
      have hstep : (((C.dartPathTop e.val).cast
          (congrArg C.oneSkeletonVert e.property.1.symm)
              (congrArg C.oneSkeletonVert e.property.2.symm)).map
          f₁.continuous).cast (hf₁v b).symm (hf₁v c).symm = fE e.val := by
        ext t; exact C.oneSkeletonLift_dartPathTop _ _ _ e.val t
      have hmul :
          _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (((C.serrePathToTopPath (p.cons e)).map f₁.continuous).cast
              (hf₁v u).symm (hf₁v c).symm)) =
          _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fE e.val)) *
            _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              (((C.serrePathToTopPath p).map f₁.continuous).cast
                (hf₁v u).symm (hf₁v b).symm)) := by
        rw [_root_.FundamentalGroup.mul_def]
        refine congrArg _root_.FundamentalGroup.fromPath (Quotient.sound ?_)
        rw [C.serrePathToTopPath_cons, Path.map_trans, ← hstep]
        let q₁ := (C.serrePathToTopPath p).map f₁.continuous
        let q₂ := ((C.dartPathTop e.val).cast (congrArg C.oneSkeletonVert e.property.1.symm)
          (congrArg C.oneSkeletonVert e.property.2.symm)).map f₁.continuous
        have heq : (q₁.trans q₂).cast (hf₁v u).symm (hf₁v c).symm =
            (q₁.cast (hf₁v u).symm (hf₁v b).symm).trans (q₂.cast (hf₁v b).symm (hf₁v c).symm) := by
          ext t; simp [Path.trans_apply]
        change ((q₁.trans q₂).cast (hf₁v u).symm (hf₁v c).symm).Homotopic _
        rw [heq]
      rw [hmul, ih, hfE_class e.val, ← mul_inv_rev, ← map_mul]
      congr 2
      have hdecomp : PathClass.mk (C := C) (((T.path v₀ u).comp (p.cons e)).comp (T.path c v₀)) =
          PathClass.mk (C := C) (((T.path v₀ u).comp p).comp (T.path b v₀)) * baseClass e.val := by
        rcases e with ⟨d, rfl, rfl⟩
        have hd_eq : (⟨d, rfl, rfl⟩ : @Quiver.Hom C.graph.V C.graph.toQuiver
            (C.graph.src d) (C.graph.tgt d)) = C.graph.dart d :=
          Subtype.ext (C.graph.dart_val d).symm
        change PathClass.mk _ = (PathClass.mk _).comp (PathClass.mk _)
        rw [hd_eq, C.graph.dart_val, ← PathClass.comp_mk, ← PathClass.comp_mk, ← PathClass.comp_mk,
          ← PathClass.comp_mk, ← PathClass.comp_mk]
        have hcons : PathClass.mk (C := C) (p.cons (C.graph.dart d)) =
            (PathClass.mk p).comp (PathClass.mk (C.graph.dart d).toPath) := by
          rw [PathClass.comp_mk, Quiver.Path.comp_toPath_eq_cons]
        have hcons2 : PathClass.mk (C := C) ((T.path v₀ (C.graph.src d)).cons (C.graph.dart d)) =
            (PathClass.mk (T.path v₀ (C.graph.src d))).comp
              (PathClass.mk (C.graph.dart d).toPath) := by
          rw [PathClass.comp_mk, Quiver.Path.comp_toPath_eq_cons]
        rw [hcons, hcons2]
        have hinv : (PathClass.mk (C := C) (T.path (C.graph.src d) v₀)).comp
            (PathClass.mk (T.path v₀ (C.graph.src d))) = PathClass.id (C.graph.src d) := by
          rw [← T.reverse_path v₀ (C.graph.src d), ← PathClass.inv_mk, PathClass.inv_comp]
        simp only [PathClass.comp_assoc]
        conv_rhs => rw [← PathClass.comp_assoc (PathClass.mk (T.path (C.graph.src d) v₀)), hinv,
          PathClass.id_comp]
      rw [hdecomp]
  have hface_ext : ∀ f : C.Face, ∃ F : TopCat.disk.{0} 2 ⟶ TopCat.of Z,
      TopCat.diskBoundaryInclusion.{0} 2 ≫ F = C.faceAttachingMap f ≫ TopCat.ofHom f₁ := by
    intro f
    rw [← TopCat.Hom.nullhomotopic_iff_exists_diskBoundaryInclusion_comp_eq]
    have hloop_null : ((C.faceBoundaryPath f).map f₁.continuous).Homotopic
        (Path.refl (f₁ (C.oneSkeletonVert (C.faceBase f)))) := by
      have h1 := (C.faceBoundaryPath_homotopic_serrePathToTopPath f).map f₁
      have h2 := hpath_eval (C.faceBoundary f)
      have hfb : PathClass.mk (C := C)
          (((T.path v₀ (C.faceBase f)).comp (C.faceBoundary f)).comp (T.path (C.faceBase f) v₀)) =
          1 := by
        refine Quotient.sound ((PathHomotopic.cancel_face f (T.path v₀ (C.faceBase f))
          (T.path (C.faceBase f) v₀)).trans ?_)
        rw [← T.reverse_path v₀ (C.faceBase f)]
        exact PathHomotopic.comp_reverse_self _
      rw [hfb, map_one, inv_one] at h2
      have h3 : (((C.serrePathToTopPath (C.faceBoundary f)).map f₁.continuous).cast
          (hf₁v (C.faceBase f)).symm (hf₁v (C.faceBase f)).symm).Homotopic (Path.refl z₀) :=
        Quotient.exact (congrArg CategoryTheory.End.asHom h2)
      have h4 : ((C.serrePathToTopPath (C.faceBoundary f)).map f₁.continuous).Homotopic
          (Path.refl (f₁ (C.oneSkeletonVert (C.faceBase f)))) := by
        have hcast := path_cast_homotopic_cast h3 (hf₁v (C.faceBase f)) (hf₁v (C.faceBase f))
        have hl : ((((C.serrePathToTopPath (C.faceBoundary f)).map f₁.continuous).cast
            (hf₁v (C.faceBase f)).symm (hf₁v (C.faceBase f)).symm).cast
            (hf₁v (C.faceBase f)) (hf₁v (C.faceBase f))) =
            (C.serrePathToTopPath (C.faceBoundary f)).map f₁.continuous := by ext; rfl
        have hr : (Path.refl z₀).cast (hf₁v (C.faceBase f)) (hf₁v (C.faceBase f)) =
            Path.refl (f₁ (C.oneSkeletonVert (C.faceBase f))) := by ext; exact (hf₁v _).symm
        rwa [hl, hr] at hcast
      exact h1.trans h4
    obtain ⟨H⟩ := hloop_null
    have hq : IsQuotientMap TauCeti.unitToCircle :=
      TauCeti.unitToCircle.continuous.isClosedMap.isQuotientMap
        TauCeti.unitToCircle.continuous TauCeti.unitToCircle_surjective
    have hfib : ∀ (s : I) (a b : I), TauCeti.unitToCircle a = TauCeti.unitToCircle b →
        H (s, a) = H (s, b) := fun s a b hab ↦ by
      rcases TauCeti.eq_or_of_unitToCircle_eq hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hcirc : (f₁.comp (C.faceBoundaryPath f).toCircle).Homotopic
        (ContinuousMap.const Circle (f₁ (C.oneSkeletonVert (C.faceBase f)))) :=
      ⟨hq.liftHomotopy H.toHomotopy hfib
        (fun t ↦ by simp [Path.toCircle_unitToCircle]) (fun _ ↦ rfl)⟩
    refine ⟨f₁ (C.oneSkeletonVert (C.faceBase f)), ?_⟩
    obtain ⟨Hc⟩ := hcirc
    exact ⟨{ toFun st := Hc (st.1, diskBoundaryTwoHomeomorphCircle st.2)
             continuous_toFun := Hc.continuous.comp
               (continuous_fst.prodMk (diskBoundaryTwoHomeomorphCircle.continuous.comp
                 continuous_snd))
             map_zero_left s := by
               change Hc (0, diskBoundaryTwoHomeomorphCircle s) =
                 f₁ (C.faceAttachingMap f s)
               rw [Hc.apply_zero, C.faceAttachingMap_apply]; rfl
             map_one_left s := Hc.apply_one _ }⟩
  choose F hF using hface_ext
  let f : C(C.Realization, Z) := C.realizationLift f₁ F hF
  have hf_incl : f.comp C.realizationIncl = f₁ := C.realizationLift_comp_incl f₁ F hF
  have hf0 : f (C.realizationVert v₀) = z₀ := by
    change (f.comp C.realizationIncl) (C.oneSkeletonVert v₀) = z₀
    rw [hf_incl, hf₁v v₀]
  refine ⟨f, hf0, MonoidHom.ext fun g ↦ ?_⟩
  induction g using Quotient.ind with | _ p =>
  change _root_.FundamentalGroup.mapOfEq f hf0
      (C.toTopFundamentalGroup v₀ (PathClass.mk p)) = ψ (PathClass.mk p)
  rw [C.toTopFundamentalGroup_mk, _root_.FundamentalGroup.mapOfEq_apply]
  have hmap : (((C.serrePathToTopPath p.reverse).map C.realizationIncl.continuous).map
      f.continuous).cast hf0.symm hf0.symm =
      (((C.serrePathToTopPath p.reverse).map f₁.continuous).cast
        (hf₁v v₀).symm (hf₁v v₀).symm) := by
    ext t
    change f (C.realizationIncl (C.serrePathToTopPath p.reverse t)) =
      f₁ (C.serrePathToTopPath p.reverse t)
    exact congrFun (congrArg DFunLike.coe hf_incl) _
  have heq : _root_.FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk ((C.serrePathToTopPath p.reverse).map
        C.realizationIncl.continuous)).map f |>.cast hf0.symm hf0.symm) =
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((C.serrePathToTopPath p.reverse).map f₁.continuous).cast
          (hf₁v v₀).symm (hf₁v v₀).symm)) := by
    rw [← Path.Homotopic.Quotient.mk_map, ← hmap]; rfl
  change _root_.FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk ((C.serrePathToTopPath p.reverse).map
        C.realizationIncl.continuous)).map f |>.cast hf0.symm hf0.symm) = ψ (PathClass.mk p)
  rw [heq, hpath_eval p.reverse]
  simp only [T.path_self, Quiver.Path.nil_comp, Quiver.Path.comp_nil]
  rw [← PathClass.inv_mk]
  change (ψ (PathClass.mk p)⁻¹)⁻¹ = ψ (PathClass.mk p)
  rw [map_inv, inv_inv]

/-- **Injectivity of `C.toTopFundamentalGroup v₀`**: proved via the classifying space
`K(C.FundamentalGroup v₀, 1)`. -/
theorem toTopFundamentalGroup_injective (hC : C.IsPathConnected) (v₀ : C.graph.V) :
    Function.Injective (C.toTopFundamentalGroup v₀) := by
  obtain ⟨f, hf, hψ⟩ := C.exists_mapOfEq_comp_toTopFundamentalGroup hC v₀
    (TauCeti.classifyingSpaceFundamentalGroupMulEquiv (C.FundamentalGroup v₀)).symm.toMonoidHom
  refine Function.Injective.of_comp (f := _root_.FundamentalGroup.mapOfEq f hf) ?_
  rw [← MonoidHom.coe_comp, hψ]
  exact (TauCeti.classifyingSpaceFundamentalGroupMulEquiv _).symm.injective

/-- Attaching the face 2-cells to `C.OneSkeleton` induces a surjection on `π₁`, by skeletal
compression (`TauCeti.exists_path_homotopic_skeletonLT`). -/
theorem surjective_map_realizationIncl (x₀ : C.OneSkeleton) :
    Function.Surjective (_root_.FundamentalGroup.map C.realizationIncl x₀) :=
  fun g ↦ C.surjective_map_realizationIncl_aux x₀ g

/-- In `C.OneSkeleton`, every loop at `C.oneSkeletonVert v₀` is homotopic (relative to endpoints)
to a combinatorial Serre-graph path loop `C.serrePathToTopPath p`, proved via spanning-tree
collapse onto a wedge of circles. -/
theorem exists_serrePathToTopPath_homotopic_of_loop (hC : C.IsPathConnected) (v₀ : C.graph.V)
    (γ : Path (C.oneSkeletonVert v₀) (C.oneSkeletonVert v₀)) :
    ∃ p : C.graph.Path v₀ v₀, (C.serrePathToTopPath p).Homotopic γ := by
  classical
  have hconn : C.graph.Connected := C.isPathConnected_iff_connected.mp hC
  obtain ⟨T⟩ := C.graph.exists_spanningTree hconn
  let S := {e : C.graph.GeomEdge // C.geomEdgeRep e ∉ T.darts}
  let sLoop (s : S) : Path (TauCeti.WedgeSum.base (fun _ : S ↦ (1 : Circle)))
      (TauCeti.WedgeSum.base (fun _ : S ↦ (1 : Circle))) :=
    (Circle.expLoop.map (TauCeti.WedgeSum.incl (fun _ : S ↦ (1 : Circle)) s).continuous).cast
      (TauCeti.WedgeSum.incl_apply_self s).symm (TauCeti.WedgeSum.incl_apply_self s).symm
  let qE (d : C.graph.E) : Path (TauCeti.WedgeSum.base (fun _ : S ↦ (1 : Circle)))
      (TauCeti.WedgeSum.base (fun _ : S ↦ (1 : Circle))) :=
    let e := C.graph.toGeomEdge d
    if he : C.geomEdgeRep e ∉ T.darts then
      if d = C.geomEdgeRep e then sLoop ⟨e, he⟩ else (sLoop ⟨e, he⟩).symm
    else
      Path.refl _
  have hqE_rev (d : C.graph.E) (t : I) : qE (C.graph.rev d) t = qE d (unitInterval.symm t) := by
    dsimp only [qE]
    rw [C.graph.toGeomEdge_rev]
    set e := C.graph.toGeomEdge d
    by_cases he : C.geomEdgeRep e ∉ T.darts
    · rw [dite_eq_left he, dite_eq_left he]
      rcases C.dart_eq_geomEdgeRep_or_rev d with hd | hd
      · have hne : C.graph.rev d ≠ C.geomEdgeRep e := by rw [hd]; exact C.graph.rev_ne _
        rw [ite_eq_right hne, ite_eq_left hd]; rfl
      · have hrev : C.graph.rev d = C.geomEdgeRep e := by rw [hd, C.graph.rev_rev]
        have hne : d ≠ C.geomEdgeRep e := by rw [hd]; exact C.graph.rev_ne _
        rw [ite_eq_left hrev, ite_eq_right hne]
        simp [Path.symm_apply]
    · rw [dite_eq_right he, dite_eq_right he]; rfl
  let qMap : C(C.OneSkeleton, TauCeti.WedgeSum fun _ : S ↦ (1 : Circle)) :=
    C.oneSkeletonLift (fun _ ↦ TauCeti.WedgeSum.base _) qE hqE_rev
  let chordSerre (s : S) : C.graph.Path v₀ v₀ :=
    ((T.path v₀ (C.graph.src (C.geomEdgeRep s.val))).cons
      (C.graph.dart (C.geomEdgeRep s.val))).comp (T.path (C.graph.tgt (C.geomEdgeRep s.val)) v₀)
  let sMap : C(TauCeti.WedgeSum fun _ : S ↦ (1 : Circle), C.OneSkeleton) :=
    TauCeti.WedgeSum.lift (fun s ↦ (C.serrePathToTopPath (chordSerre s)).toCircle)
      (C.oneSkeletonVert v₀) fun s ↦ (C.serrePathToTopPath (chordSerre s)).toCircle_one
  have hrev_top : ∀ {x y : C.graph.V} (r : C.graph.Path x y),
      (C.serrePathToTopPath r.reverse).Homotopic (C.serrePathToTopPath r).symm := by
    intro x y r
    induction r with
    | nil =>
      have hnil : (.nil : C.graph.Path x x).reverse = .nil := rfl
      rw [hnil, C.serrePathToTopPath_nil]
      exact Path.Homotopic.refl _
    | @cons b c r e ih =>
      have hrev_cons : (r.cons e).reverse = (Quiver.reverse e).toPath.comp r.reverse := rfl
      rw [hrev_cons]
      refine (C.serrePathToTopPath_comp (Quiver.reverse e).toPath r.reverse).trans ?_
      have he1 : (C.serrePathToTopPath (Quiver.reverse e).toPath).Homotopic
          ((C.dartPathTop e.val).cast (congrArg C.oneSkeletonVert e.property.1.symm)
            (congrArg C.oneSkeletonVert e.property.2.symm)).symm := by
        rw [show (Quiver.reverse e).toPath = Quiver.Path.nil.cons (Quiver.reverse e) from rfl,
          C.serrePathToTopPath_cons, C.serrePathToTopPath_nil]
        refine (Path.Homotopic.refl_trans _).trans ?_
        have heq : (C.dartPathTop (Quiver.reverse e).val).cast
            (congrArg C.oneSkeletonVert (Quiver.reverse e).property.1.symm)
            (congrArg C.oneSkeletonVert (Quiver.reverse e).property.2.symm) =
            ((C.dartPathTop e.val).cast (congrArg C.oneSkeletonVert e.property.1.symm)
              (congrArg C.oneSkeletonVert e.property.2.symm)).symm := by
          ext t
          have hr := congrFun (congrArg DFunLike.coe (C.dartPathTop_rev e.val)) t
          simp only [Path.cast_coe, Path.symm_apply, Function.comp_apply] at hr ⊢
          rw [C.graph.reverse_val]; exact hr
        rw [heq]
      refine (Path.Homotopic.hcomp he1 ih).trans ?_
      exact Path.Homotopic.Quotient.exact (by simp)
  have hTreeHom : ∀ {a b : C.graph.V} (hadj : C.graph.E) (ha : C.graph.src hadj = a)
      (hb : C.graph.tgt hadj = b) (htree : hadj ∈ T.darts),
      ((C.serrePathToTopPath (T.path v₀ a)).trans
        (((C.dartPathTop hadj).cast (congrArg C.oneSkeletonVert ha.symm)
          (congrArg C.oneSkeletonVert hb.symm)).trans
          (C.serrePathToTopPath (T.path v₀ b)).symm)).Homotopic
        (Path.refl (C.oneSkeletonVert v₀)) := by
    intro a b d ha hb htree
    have h1D : ∀ {u v : C.graph.V} {p₁ p₂ : C.graph.Path u v},
        SerreGraph.Path.Homotopic C.graph p₁ p₂ →
          (C.serrePathToTopPath p₁).Homotopic (C.serrePathToTopPath p₂) := by
      intro u v p₁ p₂ hh
      induction hh with
      | refl _ => exact .refl _
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | cons _ e ih =>
        rw [C.serrePathToTopPath_cons, C.serrePathToTopPath_cons]
        exact Path.Homotopic.hcomp ih (Path.Homotopic.refl
          ((C.dartPathTop e.val).cast (congrArg C.oneSkeletonVert e.property.1.symm)
            (congrArg C.oneSkeletonVert e.property.2.symm)))
      | backtrack p e =>
        rw [C.serrePathToTopPath_cons, C.serrePathToTopPath_cons]
        have hrev : (C.dartPathTop (Quiver.reverse e).val).cast
            (congrArg C.oneSkeletonVert (Quiver.reverse e).property.1.symm)
            (congrArg C.oneSkeletonVert (Quiver.reverse e).property.2.symm) =
            ((C.dartPathTop e.val).cast (congrArg C.oneSkeletonVert e.property.1.symm)
              (congrArg C.oneSkeletonVert e.property.2.symm)).symm := by
          ext t
          have hr := congrFun (congrArg DFunLike.coe (C.dartPathTop_rev e.val)) t
          simp only [Path.cast_coe, Path.symm_apply, Function.comp_apply] at hr ⊢
          rw [C.graph.reverse_val]; exact hr
        rw [hrev]
        exact (Path.Homotopic.trans_assoc _ _ _).trans
          ((Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_symm _)).trans
            (Path.Homotopic.trans_refl _))
    let w := ((T.path v₀ a).cons ⟨d, ha, hb⟩).comp (T.path v₀ b).reverse
    have hwT : ∀ x ∈ SerreGraph.Path.darts C.graph w, x ∈ T.darts := by
      intro x hx
      simp only [w, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons,
        T.reverse_path, List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | rfl) | hx
      · exact T.mem_of_mem_darts_path hx
      · exact htree
      · exact T.mem_of_mem_darts_path hx
    have hred_eq : SerreGraph.Path.reduce C.graph w = .nil := by
      apply (C.graph.isAcyclic_restrict_iff T.darts T.rev_mem).mp T.isTree.isAcyclic v₀
        _ (SerreGraph.Path.isReduced_reduce C.graph w)
      intro x hx
      exact hwT x ((SerreGraph.Path.darts_reduce_sublist C.graph w).subset hx)
    have hw_nil : (C.serrePathToTopPath w).Homotopic (Path.refl (C.oneSkeletonVert v₀)) := by
      simpa [hred_eq] using h1D (SerreGraph.Path.homotopic_reduce C.graph w)
    have hdecomp : (C.serrePathToTopPath w).Homotopic
        ((C.serrePathToTopPath (T.path v₀ a)).trans
          (((C.dartPathTop d).cast (congrArg C.oneSkeletonVert ha.symm)
            (congrArg C.oneSkeletonVert hb.symm)).trans
            (C.serrePathToTopPath (T.path v₀ b)).symm)) := by
      refine (C.serrePathToTopPath_comp ((T.path v₀ a).cons ⟨d, ha, hb⟩)
        (T.path v₀ b).reverse).trans ?_
      rw [C.serrePathToTopPath_cons]
      exact (Path.Homotopic.trans_assoc _ _ _).trans
        (Path.Homotopic.hcomp (Path.Homotopic.refl _)
          (Path.Homotopic.hcomp (Path.Homotopic.refl
            ((C.dartPathTop d).cast (congrArg C.oneSkeletonVert ha.symm)
              (congrArg C.oneSkeletonVert hb.symm))) (hrev_top (T.path v₀ b))))
    exact hdecomp.symm.trans hw_nil
  let vPath (v : C.graph.V) : Path (C.oneSkeletonVert v₀) (C.oneSkeletonVert v) :=
    (Path.refl (C.oneSkeletonVert v₀)).trans (C.serrePathToTopPath (T.path v₀ v))
  have hG_exists : ∀ e : C.graph.GeomEdge,
      ∃ G : C(I × I, C.OneSkeleton),
        (∀ t, G (0, t) = sMap (qMap (C.oneSkeletonEdge e t))) ∧
        (∀ t, G (1, t) = C.oneSkeletonEdge e t) ∧
        (∀ s, G (s, 0) = vPath (C.graph.src (C.geomEdgeRep e)) s) ∧
        (∀ s, G (s, 1) = vPath (C.graph.tgt (C.geomEdgeRep e)) s) := by
    intro e
    let d := C.geomEdgeRep e
    let u := C.graph.src d
    let v := C.graph.tgt d
    let p₁ := C.serrePathToTopPath (T.path v₀ u)
    let p₂ := C.serrePathToTopPath (T.path v₀ v)
    let γ_d := C.oneSkeletonEdge e
    have hγ_eq : ∀ t, C.dartPathTop d t = γ_d t := fun t ↦ C.dartPathTop_geomEdgeRep e t
    let a_fn (s : ℝ) : ℝ := (1 - s) / 4
    let b_fn (s : ℝ) : ℝ := (1 + s) / 2
    have hden : ∀ s : I, 0 < 1 + 3 * s.val := fun s ↦ by linarith [s.property.1]
    let idx₁ (st : I × I) : I := Set.projIcc 0 1 zero_le_one (st.1.val + 4 * st.2.val)
    let idx₂ (st : I × I) : I :=
      Set.projIcc 0 1 zero_le_one ((4 * st.2.val - (1 - st.1.val)) / (1 + 3 * st.1.val))
    let idx₃ (st : I × I) : I := Set.projIcc 0 1 zero_le_one (2 + st.1.val - 2 * st.2.val)
    let Rfun (st : I × I) : C.OneSkeleton :=
      if st.2.val ≤ a_fn st.1.val then p₁ (idx₁ st)
      else if st.2.val ≤ b_fn st.1.val then γ_d (idx₂ st) else p₂ (idx₃ st)
    have hRcont : Continuous Rfun := by
      have hs : Continuous (fun st : I × I ↦ (st.1 : ℝ)) :=
        continuous_subtypeVal.comp continuous_fst
      have ht : Continuous (fun st : I × I ↦ (st.2 : ℝ)) :=
        continuous_subtypeVal.comp continuous_snd
      refine continuous_if_le ht (by unfold a_fn; fun_prop)
        (p₁.continuous.comp (continuous_projIcc.comp
          (hs.add (continuous_const.mul ht)))).continuousOn
        ?_ ?_
      · refine (continuous_if_le ht (by unfold b_fn; fun_prop)
          (γ_d.continuous.comp (continuous_projIcc.comp (Continuous.div
            ((continuous_const.mul ht).sub (continuous_const.sub hs))
            (continuous_const.add (continuous_const.mul hs))
            fun st ↦ (hden st.1).ne'))).continuousOn
          (p₂.continuous.comp (continuous_projIcc.comp
            ((continuous_const.add hs).sub (continuous_const.mul ht)))).continuousOn
          fun st hstb ↦ ?_).continuousOn
        have h2 : idx₂ st = 1 := Subtype.ext <| by
          have hval : (4 * st.2.val - (1 - st.1.val)) / (1 + 3 * st.1.val) = 1 :=
            (div_eq_one_iff_eq (hden st.1).ne').mpr (by dsimp [b_fn] at hstb; linarith)
          dsimp only [idx₂]; rw [hval, Set.projIcc_right]; rfl
        have h3 : idx₃ st = 1 := Subtype.ext <| by
          have hval : 2 + st.1.val - 2 * st.2.val = 1 := by dsimp [b_fn] at hstb; linarith
          dsimp only [idx₃]; rw [hval, Set.projIcc_right]; rfl
        change γ_d (idx₂ st) = p₂ (idx₃ st)
        rw [h2, h3, C.oneSkeletonEdge_one, p₂.target]
      · intro st hsta
        rw [ite_eq_left (hsta.le.trans (by dsimp [a_fn, b_fn]; linarith [st.1.property.1]))]
        have h1 : idx₁ st = 1 := Subtype.ext <| by
          have hval : st.1.val + 4 * st.2.val = 1 := by dsimp [a_fn] at hsta; linarith
          dsimp only [idx₁]; rw [hval, Set.projIcc_right]; rfl
        have h2 : idx₂ st = 0 := Subtype.ext <| by
          have hval : (4 * st.2.val - (1 - st.1.val)) / (1 + 3 * st.1.val) = 0 :=
            div_eq_zero_iff.mpr (Or.inl (by dsimp [a_fn] at hsta; linarith))
          dsimp only [idx₂]; rw [hval, Set.projIcc_left]; rfl
        rw [h1, h2, p₁.target, C.oneSkeletonEdge_zero]
    let R : C(I × I, C.OneSkeleton) := ⟨Rfun, hRcont⟩
    have hR0 : ∀ t : I, R (0, t) =
        ((p₁.trans (C.dartPathTop d)).trans p₂.symm) t := fun t ↦ by
      dsimp only [R, Rfun, ContinuousMap.coe_mk, a_fn, b_fn]
      rw [Path.trans_apply]
      by_cases ht1 : t.val ≤ 1 / 4
      · rw [ite_eq_left (by simp; linarith), dite_eq_left (by linarith), Path.trans_apply,
          dite_eq_left (by linarith)]
        congr 1; apply Subtype.ext
        change (Set.projIcc 0 1 zero_le_one ((0 : I).val + 4 * t.val) : ℝ) = 2 * (2 * t.val)
        rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
          ⟨by simp; linarith [t.property.1], by simp; linarith⟩)]; simp; ring
      · by_cases ht2 : t.val ≤ 1 / 2
        · rw [ite_eq_right (by simp; linarith), ite_eq_left (by simp; linarith),
            dite_eq_left ht2, Path.trans_apply, dite_eq_right (by linarith), hγ_eq]
          congr 1; apply Subtype.ext
          change (Set.projIcc 0 1 zero_le_one
            ((4 * t.val - (1 - (0 : I).val)) / (1 + 3 * (0 : I).val)) : ℝ) = 2 * (2 * t.val) - 1
          rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
            ⟨by simp; linarith, by simp; linarith⟩)]; simp; ring
        · rw [ite_eq_right (by simp; linarith), ite_eq_right (by simp; linarith),
            dite_eq_right ht2, Path.symm_apply]
          congr 1; apply Subtype.ext
          change (Set.projIcc 0 1 zero_le_one (2 + (0 : I).val - 2 * t.val) : ℝ) =
              1 - (2 * t.val - 1)
          rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
            ⟨by simp; linarith [t.property.2], by simp; linarith⟩)]; simp; ring
    have hR1 : ∀ t : I, R (1, t) = γ_d t := fun t ↦ by
      dsimp only [R, Rfun, ContinuousMap.coe_mk]
      by_cases ht0 : t = 0
      · subst ht0
        rw [ite_eq_left (by simp [a_fn])]
        have h1 : idx₁ (1, 0) = 1 := Subtype.ext (by simp [idx₁])
        rw [h1, p₁.target, C.oneSkeletonEdge_zero]
      · have hgt : ¬ (t.val ≤ a_fn (1 : I).val) := by
          simpa [a_fn] using unitInterval.pos_iff_ne_zero.mpr ht0
        rw [ite_eq_right hgt, ite_eq_left (by dsimp [b_fn]; linarith [t.property.2])]
        congr 1; apply Subtype.ext
        change (Set.projIcc 0 1 zero_le_one
          ((4 * t.val - (1 - (1 : I).val)) / (1 + 3 * (1 : I).val)) : ℝ) = t.val
        rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
          ⟨by simp; linarith [t.property.1], by simp; linarith [t.property.2]⟩)]; simp; ring
    have hRl : ∀ s : I, R (s, 0) = p₁ s := fun s ↦ by
      dsimp only [R, Rfun, ContinuousMap.coe_mk]
      rw [ite_eq_left (by simp [a_fn]; linarith [s.property.2])]
      congr 1; apply Subtype.ext
      change (Set.projIcc 0 1 zero_le_one (s.val + 4 * (0 : I).val) : ℝ) = s.val
      rw [congrArg Subtype.val
          (Set.projIcc_of_mem zero_le_one ⟨by simp [s.property.1], by simp [s.property.2]⟩)]
      simp
    have hRr : ∀ s : I, R (s, 1) = p₂ s := fun s ↦ by
      dsimp only [R, Rfun, ContinuousMap.coe_mk]
      by_cases hs1 : s = 1
      · subst hs1
        rw [ite_eq_right (by simp [a_fn]), ite_eq_left (by simp [b_fn])]
        have h2 : idx₂ (1, 1) = 1 := Subtype.ext (by simp [idx₂]; norm_num)
        rw [h2, C.oneSkeletonEdge_one, p₂.target]
      · have hlt1 : s.val < 1 := unitInterval.lt_one_iff_ne_one.mpr hs1
        rw [ite_eq_right (by simp [a_fn]; linarith [s.property.1]),
          ite_eq_right (by simp [b_fn]; linarith)]
        congr 1; apply Subtype.ext
        change (Set.projIcc 0 1 zero_le_one (2 + s.val - 2 * (1 : I).val) : ℝ) = s.val
        rw [congrArg Subtype.val
          (Set.projIcc_of_mem zero_le_one ⟨by simp [s.property.1], by simp [s.property.2]⟩)]
        simp
    let sqTopPath : Path (C.oneSkeletonVert v₀) (C.oneSkeletonVert v₀) :=
      { toFun t := sMap (qMap (γ_d t))
        continuous_toFun := sMap.continuous.comp (qMap.continuous.comp γ_d.continuous)
        source' := by
          have h0 : γ_d 0 = C.oneSkeletonVert u := C.oneSkeletonEdge_zero e
          change sMap (qMap (γ_d 0)) = _
          rw [h0, C.oneSkeletonLift_vert, TauCeti.WedgeSum.lift_base]
        target' := by
          have h1 : γ_d 1 = C.oneSkeletonVert v := C.oneSkeletonEdge_one e
          change sMap (qMap (γ_d 1)) = _
          rw [h1, C.oneSkeletonLift_vert, TauCeti.WedgeSum.lift_base] }
    have hL_hom : sqTopPath.Homotopic ((p₁.trans (C.dartPathTop d)).trans p₂.symm) := by
      have hqMap_γ : ∀ t : I, qMap (γ_d t) = qE d t := fun t ↦ by
        rw [← hγ_eq t]; exact C.oneSkeletonLift_dartPathTop _ _ _ d t
      by_cases he : d ∉ T.darts
      · have hlhs : ∀ t : I, sqTopPath t =
            C.serrePathToTopPath (chordSerre ⟨e, he⟩) t := fun t ↦ by
          change sMap (qMap (γ_d t)) = _
          rw [hqMap_γ t]
          dsimp only [qE]
          have hge : C.graph.toGeomEdge d = e := C.toGeomEdge_geomEdgeRep e
          have hd_self : d = C.geomEdgeRep (C.graph.toGeomEdge d) := by rw [hge]
          have he' : C.geomEdgeRep (C.graph.toGeomEdge d) ∉ T.darts := by rwa [hge]
          rw [dite_eq_left he', ite_eq_left hd_self]
          change sMap (TauCeti.WedgeSum.incl _ ⟨C.graph.toGeomEdge d, he'⟩ (Circle.expLoop t)) = _
          have hs_eq : (⟨C.graph.toGeomEdge d, he'⟩ : S) = ⟨e, he⟩ := Subtype.ext hge
          rw [hs_eq, TauCeti.WedgeSum.lift_incl,
            show Circle.expLoop t = TauCeti.unitToCircle t from
              (Circle.expLoop_apply t).trans (TauCeti.unitToCircle_apply t).symm,
            Path.toCircle_unitToCircle]
        have hpath_eq : sqTopPath = C.serrePathToTopPath (chordSerre ⟨e, he⟩) :=
          Path.ext (funext hlhs)
        rw [hpath_eq]
        refine (C.serrePathToTopPath_comp _ _).trans ?_
        rw [C.serrePathToTopPath_cons]
        refine Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl _) ?_) ?_
        · have hcast_id : (C.dartPathTop (C.graph.dart d).val).cast
              (congrArg C.oneSkeletonVert (C.graph.dart d).property.1.symm)
              (congrArg C.oneSkeletonVert (C.graph.dart d).property.2.symm) = C.dartPathTop d := by
            ext t
            have hdval : (C.graph.dart d).val = d := C.graph.dart_val d
            change C.dartPathTop (C.graph.dart d).val t = C.dartPathTop d t
            rw [hdval]
          rw [hcast_id]
        · rw [← T.reverse_path v₀ v]; exact hrev_top (T.path v₀ v)
      · have he_in : d ∈ T.darts := by by_contra h'; exact he h'
        have hlhs : ∀ t : I, sqTopPath t = C.oneSkeletonVert v₀ := fun t ↦ by
          change sMap (qMap (γ_d t)) = _
          rw [hqMap_γ t]
          dsimp only [qE]
          have hge : C.graph.toGeomEdge d = e := C.toGeomEdge_geomEdgeRep e
          have he' : ¬ (C.geomEdgeRep (C.graph.toGeomEdge d) ∉ T.darts) := by
            rw [hge]; exact not_not.mpr he_in
          rw [dite_eq_right he']
          exact TauCeti.WedgeSum.lift_base _ _ _
        have hpath_eq : sqTopPath = Path.refl (C.oneSkeletonVert v₀) := Path.ext (funext hlhs)
        rw [hpath_eq]
        exact ((Path.Homotopic.trans_assoc _ _ _).trans (hTreeHom d rfl rfl he_in)).symm
    obtain ⟨L⟩ := hL_hom
    let j₁ (s : I) : I := Set.projIcc 0 1 zero_le_one (2 * s.val)
    let j₂ (s : I) : I := Set.projIcc 0 1 zero_le_one (2 * s.val - 1)
    let G_I : C(I × I, C.OneSkeleton) :=
      ⟨fun st ↦ if st.1.val ≤ (1 / 2 : ℝ) then L (j₁ st.1, st.2) else R (j₂ st.1, st.2), by
        refine continuous_if_le (continuous_subtypeVal.comp continuous_fst) continuous_const
          (L.continuous.comp ((continuous_projIcc.comp (continuous_const.mul
            (continuous_subtypeVal.comp continuous_fst))).prodMk continuous_snd)).continuousOn
          (R.continuous.comp ((continuous_projIcc.comp ((continuous_const.mul
            (continuous_subtypeVal.comp continuous_fst)).sub
            continuous_const)).prodMk continuous_snd)).continuousOn fun st hst ↦ ?_
        have hj1 : j₁ st.1 = 1 := Subtype.ext (by simp [j₁, hst])
        have hj2 : j₂ st.1 = 0 := Subtype.ext (by simp [j₂, hst])
        rw [hj1, hj2, L.apply_one, hR0]
        rfl⟩
    refine ⟨G_I, fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · dsimp only [G_I, ContinuousMap.coe_mk]
      rw [ite_eq_left (by norm_num)]
      have hj0 : j₁ 0 = 0 := Subtype.ext (by simp [j₁])
      rw [hj0, L.apply_zero]; rfl
    · dsimp only [G_I, ContinuousMap.coe_mk]
      rw [ite_eq_right (by norm_num)]
      have hj1 : j₂ 1 = 1 := Subtype.ext (by simp [j₂]; norm_num)
      rw [hj1, hR1]
    · change G_I (s, 0) = vPath u s
      dsimp only [G_I, ContinuousMap.coe_mk, vPath]; rw [Path.trans_apply]
      split_ifs with hs
      · exact L.source (j₁ s)
      · have hj2_eq : j₂ s =
          ⟨2 * s.val - 1, by linarith [not_le.mp hs], by linarith [s.property.2]⟩ :=
          Set.projIcc_of_mem zero_le_one ⟨by linarith [not_le.mp hs], by linarith [s.property.2]⟩
        rw [hj2_eq, hRl]
    · change G_I (s, 1) = vPath v s
      dsimp only [G_I, ContinuousMap.coe_mk, vPath]; rw [Path.trans_apply]
      split_ifs with hs
      · exact L.target (j₁ s)
      · have hj2_eq : j₂ s =
          ⟨2 * s.val - 1, by linarith [not_le.mp hs], by linarith [s.property.2]⟩ :=
          Set.projIcc_of_mem zero_le_one ⟨by linarith [not_le.mp hs], by linarith [s.property.2]⟩
        rw [hj2_eq, hRr]
  have hH_rel : (sMap.comp qMap).HomotopicRel (.id C.OneSkeleton) {C.oneSkeletonVert v₀} :=
    C.oneSkeleton_homotopicRel_of_cells v₀ (sMap.comp qMap) (.id C.OneSkeleton) vPath
      (fun s ↦ by simp [vPath])
      (fun v ↦ by
        change sMap (qMap (C.oneSkeletonVert v)) = vPath v 0
        rw [C.oneSkeletonLift_vert, TauCeti.WedgeSum.lift_base]; simp [vPath])
      (fun v ↦ by simp [vPath])
      hG_exists
  have hqb : qMap (C.oneSkeletonVert v₀) = TauCeti.WedgeSum.base _ :=
    C.oneSkeletonLift_vert _ _ _ v₀
  have hsb : sMap (TauCeti.WedgeSum.base _) = C.oneSkeletonVert v₀ :=
    TauCeti.WedgeSum.lift_base _ _ _
  let gW : _root_.FundamentalGroup (TauCeti.WedgeSum fun _ : S ↦ (1 : Circle))
      (TauCeti.WedgeSum.base _) :=
    _root_.FundamentalGroup.mapOfEq qMap hqb
      (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  let w : FreeGroup S := TauCeti.WedgeSum.circleFundamentalGroupMulEquiv S gW
  have hw_img : ∀ w' : FreeGroup S, ∃ p : C.graph.Path v₀ v₀,
      _root_.FundamentalGroup.mapOfEq sMap hsb
        ((TauCeti.WedgeSum.circleFundamentalGroupMulEquiv S).symm w') =
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (C.serrePathToTopPath p)) := by
    intro w'
    induction w' using FreeGroup.induction_on with
    | one =>
      refine ⟨.nil, ?_⟩
      rw [map_one, map_one, C.serrePathToTopPath_nil]; rfl
    | of s =>
      refine ⟨chordSerre s, ?_⟩
      rw [← TauCeti.WedgeSum.circleFundamentalGroupMulEquiv_expLoop s, MulEquiv.symm_apply_apply,
        _root_.FundamentalGroup.mapOfEq_comp]
      have hcomp : sMap.comp (TauCeti.WedgeSum.incl (fun _ : S ↦ (1 : Circle)) s) =
          (C.serrePathToTopPath (chordSerre s)).toCircle := by
        ext z
        exact TauCeti.WedgeSum.lift_incl (fun s ↦ (C.serrePathToTopPath (chordSerre s)).toCircle)
          (C.oneSkeletonVert v₀) (fun s ↦ (C.serrePathToTopPath (chordSerre s)).toCircle_one) s z
      rw [_root_.FundamentalGroup.mapOfEq_congr hcomp _
        (C.serrePathToTopPath (chordSerre s)).toCircle_one, Circle.mapOfEq_toCircle_expLoop]
    | inv_of s ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p.reverse, ?_⟩
      rw [map_inv, map_inv, hp, _root_.FundamentalGroup.inv_def]
      exact congrArg _root_.FundamentalGroup.fromPath (Quotient.sound (hrev_top p)).symm
    | mul w₁ w₂ ih₁ ih₂ =>
      obtain ⟨p₁, hp₁⟩ := ih₁
      obtain ⟨p₂, hp₂⟩ := ih₂
      refine ⟨p₂.comp p₁, ?_⟩
      rw [map_mul, map_mul, hp₁, hp₂, _root_.FundamentalGroup.mul_def]
      exact congrArg _root_.FundamentalGroup.fromPath
        (Quotient.sound (C.serrePathToTopPath_comp p₂ p₁)).symm
  obtain ⟨p, hp⟩ := hw_img w
  refine ⟨p, ?_⟩
  have hsq : _root_.FundamentalGroup.mapOfEq sMap hsb
      ((TauCeti.WedgeSum.circleFundamentalGroupMulEquiv S).symm w) =
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
    dsimp only [w, gW]
    rw [MulEquiv.symm_apply_apply, _root_.FundamentalGroup.mapOfEq_comp]
    have hcomp_id := _root_.FundamentalGroup.mapOfEq_eq_map_of_homotopicRel hH_rel
      (show (sMap.comp qMap) (C.oneSkeletonVert v₀) = C.oneSkeletonVert v₀ from
        (congrArg sMap hqb).trans hsb)
    refine (congrArg (· (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
      hcomp_id).trans ?_
    rw [_root_.FundamentalGroup.map_id]; rfl
  rw [hsq] at hp
  exact Quotient.exact (congrArg CategoryTheory.End.asHom hp.symm)

/-- **Surjectivity of `C.toTopFundamentalGroup v₀`**: every loop in `C.Realization` compresses into
`C.OneSkeleton` and retracts along a spanning tree to a combinatorial edge-path loop. -/
theorem toTopFundamentalGroup_surjective (hC : C.IsPathConnected) (v₀ : C.graph.V) :
    Function.Surjective (C.toTopFundamentalGroup v₀) := by
  intro g
  obtain ⟨g₁, rfl⟩ := C.surjective_map_realizationIncl (C.oneSkeletonVert v₀) g
  let γ₁ : Path (C.oneSkeletonVert v₀) (C.oneSkeletonVert v₀) :=
    Quotient.out (_root_.FundamentalGroup.toPath g₁)
  have hγ₁ : _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁) = g₁ :=
    _root_.FundamentalGroup.fromPath_mk_out g₁
  obtain ⟨p, hp⟩ := C.exists_serrePathToTopPath_homotopic_of_loop hC v₀ γ₁
  refine ⟨PathClass.mk p.reverse, ?_⟩
  rw [C.toTopFundamentalGroup_mk, Quiver.Path.reverse_reverse, ← hγ₁,
    TauCeti.FundamentalGroup.map_fromPath]
  exact congrArg _root_.FundamentalGroup.fromPath (Quotient.sound (hp.map C.realizationIncl))

/-- **Combinatorial-to-Topological Fundamental Group Isomorphism**: for any path-connected
polygonal complex `C` and vertex `v₀ : C.graph.V`, the combinatorial fundamental group
`C.FundamentalGroup v₀` is canonically isomorphic to the topological fundamental group
`FundamentalGroup C.Realization (C.realizationVert v₀)`. -/
def fundamentalGroupRealizationEquiv (hC : C.IsPathConnected) (v₀ : C.graph.V) :
    C.FundamentalGroup v₀ ≃* _root_.FundamentalGroup C.Realization (C.realizationVert v₀) :=
  MulEquiv.ofBijective (C.toTopFundamentalGroup v₀)
    ⟨C.toTopFundamentalGroup_injective hC v₀, C.toTopFundamentalGroup_surjective hC v₀⟩

@[simp]
theorem fundamentalGroupRealizationEquiv_apply (hC : C.IsPathConnected) (v₀ : C.graph.V)
    (g : C.FundamentalGroup v₀) :
    C.fundamentalGroupRealizationEquiv hC v₀ g = C.toTopFundamentalGroup v₀ g := by
  unfold fundamentalGroupRealizationEquiv
  rfl

/-- **Simple Connectivity of the Geometric Realization**: if a polygonal complex `C` is
combinatorially simply connected (`C.IsSimplyConnected`), then its topological CW realization
`C.Realization` is a `SimplyConnectedSpace`. -/
theorem simplyConnectedSpace_realization_of_isSimplyConnected (hC : C.IsSimplyConnected) :
    SimplyConnectedSpace C.Realization := by
  have : PathConnectedSpace C.Realization := C.pathConnectedSpace_realization hC.1
  obtain ⟨v₀⟩ := hC.1.1
  have : Subsingleton (C.FundamentalGroup v₀) :=
    subsingleton_fundamentalGroup_of_isSimplyConnected hC v₀
  have : Subsingleton (_root_.FundamentalGroup C.Realization (C.realizationVert v₀)) :=
    (C.fundamentalGroupRealizationEquiv hC.1 v₀).symm.injective.subsingleton
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup (C.realizationVert v₀)

end FundamentalGroupIso


end TauCeti.PolygonalComplex
