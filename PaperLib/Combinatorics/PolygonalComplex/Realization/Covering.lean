module

public import PaperLib.Combinatorics.PolygonalComplex.Realization.FundamentalGroup

import TauCeti.AlgebraicTopology.Disk
import TauCeti.AlgebraicTopology.UniversalCover.Classification.ActionCover.Basic
import TauCeti.Topology.CWComplex.Classical.Covering
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Combinatorial Covering Maps and CW-Realization Covering Theorem

This module defines combinatorial covering maps `CoveringMap C' C` between polygonal complexes,
constructs their topological realizations `CoveringMap.toOneSkeleton` and
`CoveringMap.toRealization`, proves `CoveringMap.isCoveringMap_toRealization`, and provides
surjectivity, corner-bijection, and `sideCount`-preservation APIs.

## Main declarations

- `CoveringMap`: combinatorial covering map `C' → C` of polygonal complexes.
- `CoveringMap.toOneSkeleton`, `CoveringMap.toRealization`,
  `CoveringMap.isCoveringMap_toRealization`: continuous and topological covering-map lifts.
- `CoveringMap.exists_vert_of_toRealization_eq`, `CoveringMap.mapV_surjective`,
  `CoveringMap.mapE_surjective`, `CoveringMap.mapF_surjective`, `CoveringMap.dartCornerEquiv`,
  `CoveringMap.sideCount_mapE`, `CoveringMap.corner_bijective`, `CoveringMap.cornerEquiv`,
  `CoveringMap.ofCornerBijective`: corner, surjectivity, and side-count API.

## References

* Natalia S. Dergacheva, Anton A. Klyachko, *Forester's lattices and small non-Leighton
  complexes*, arXiv:2407.06680 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology unitInterval
open scoped ContinuousMap

namespace TauCeti.PolygonalComplex

/-! ### 1. Combinatorial Covering Maps and Their CW Realizations -/

section CombinatorialCovering

/-- A combinatorial covering map `p : C' → C` of polygonal complexes: a Serre graph morphism
(`mapV`, `mapE`) together with a face map `mapF` that induces bijections on star darts at every
vertex, preserves face lengths and cyclic face boundaries, and lifts faces uniquely over every
vertex above `faceBase f`. Every `C.permCover α hα` satisfies this structure. -/
structure CoveringMap (C' C : PolygonalComplex.{0, 0, 0}) where
  /-- Map on vertices. -/
  mapV : C'.graph.V → C.graph.V
  /-- Map on darts. -/
  mapE : C'.graph.E → C.graph.E
  /-- Map on faces. -/
  mapF : C'.Face → C.Face
  mapE_src : ∀ d, C.graph.src (mapE d) = mapV (C'.graph.src d)
  mapE_rev : ∀ d, mapE (C'.graph.rev d) = C.graph.rev (mapE d)
  sides_mapF : ∀ f', C.sides (mapF f') = C'.sides f'
  side_mapF : ∀ (f' : C'.Face) (k : Fin (C'.sides f')),
    mapE (C'.side f' k) = C.side (mapF f') ⟨k.val, (sides_mapF f').symm ▸ k.isLt⟩
  star_bijective : ∀ v' : C'.graph.V,
    Function.Bijective (fun d' : {d' : C'.graph.E // C'.graph.src d' = v'} ↦
      (⟨mapE d'.val, (mapE_src d'.val).trans (congrArg mapV d'.property)⟩ :
        {d : C.graph.E // C.graph.src d = mapV v'}))
  face_lift_existsUnique : ∀ (f : C.Face) (v' : C'.graph.V),
    mapV v' = C.faceBase f →
      ∃! f' : C'.Face, mapF f' = f ∧ C'.faceBase f' = v'

namespace CoveringMap

variable {C' C : PolygonalComplex.{0, 0, 0}} (p : CoveringMap C' C)

theorem mapE_tgt (d : C'.graph.E) : C.graph.tgt (p.mapE d) = p.mapV (C'.graph.tgt d) := by
  rw [SerreGraph.tgt_def, ← p.mapE_rev, p.mapE_src, SerreGraph.tgt_def]

theorem map_toGeomEdge_eq (d : C'.graph.E) :
    C.graph.toGeomEdge (p.mapE d) =
      C.graph.toGeomEdge (p.mapE (C'.geomEdgeRep (C'.graph.toGeomEdge d))) := by
  rcases C'.dart_eq_geomEdgeRep_or_rev d with h | h
  · rw [← h]
  · conv_lhs => rw [h, p.mapE_rev, C.graph.toGeomEdge_rev]

/-- The induced map on geometric edges `C'.graph.GeomEdge → C.graph.GeomEdge`. -/
def mapGeomEdge (e' : C'.graph.GeomEdge) : C.graph.GeomEdge :=
  C.graph.toGeomEdge (p.mapE (C'.geomEdgeRep e'))

@[simp]
theorem mapGeomEdge_toGeomEdge (d : C'.graph.E) :
    p.mapGeomEdge (C'.graph.toGeomEdge d) = C.graph.toGeomEdge (p.mapE d) :=
  (p.map_toGeomEdge_eq d).symm

/-- Topological lift of a covering map `p : CoveringMap C' C` on the 1-skeleton
`C'.OneSkeleton → C.OneSkeleton`. -/
def toOneSkeleton : C(C'.OneSkeleton, C.OneSkeleton) :=
  C'.oneSkeletonLift
    (fun v' ↦ C.oneSkeletonVert (p.mapV v'))
    (fun d' ↦ (C.dartPathTop (p.mapE d')).cast
      (congrArg C.oneSkeletonVert (p.mapE_src d').symm)
      (congrArg C.oneSkeletonVert (p.mapE_tgt d').symm))
    (fun d' t ↦ by
      have hr := congrFun (congrArg DFunLike.coe (C.dartPathTop_rev (p.mapE d'))) t
      simp only [Path.cast_coe, Path.symm_apply] at hr ⊢
      rw [p.mapE_rev]
      exact hr)

@[simp]
theorem toOneSkeleton_vert (v' : C'.graph.V) :
    p.toOneSkeleton (C'.oneSkeletonVert v') = C.oneSkeletonVert (p.mapV v') :=
  C'.oneSkeletonLift_vert _ _ _ v'

@[simp]
theorem toOneSkeleton_dartPathTop (d' : C'.graph.E) (t : I) :
    p.toOneSkeleton (C'.dartPathTop d' t) = C.dartPathTop (p.mapE d') t :=
  C'.oneSkeletonLift_dartPathTop _ _ _ d' t

theorem toOneSkeleton_faceBoundaryPath (f' : C'.Face) (t : I) :
    p.toOneSkeleton (C'.faceBoundaryPath f' t) = C.faceBoundaryPath (p.mapF f') t :=
  map_faceBoundaryPath_eq p.toOneSkeleton f' (p.mapF f') (p.sides_mapF f')
    (fun k s ↦ by rw [p.toOneSkeleton_dartPathTop, p.side_mapF]) t

/-- Topological lift of a covering map `p : CoveringMap C' C` on the full 2-dimensional CW
realization `C'.Realization → C.Realization`. -/
def toRealization : C(C'.Realization, C.Realization) :=
  C'.realizationLift (C.realizationIncl.comp p.toOneSkeleton)
    (fun f' ↦ TopCat.ofHom (C.realizationFace (p.mapF f')))
    (fun f' ↦ by
      ext s
      change C.realizationFace (p.mapF f') (TopCat.diskBoundaryInclusion.{0} 2 s) =
        C.realizationIncl (p.toOneSkeleton (C'.faceAttachingMap f' s))
      rw [C.realizationFace_boundary, C'.faceAttachingMap_apply]
      obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (diskBoundaryTwoHomeomorphCircle s)
      rw [← ht, Path.toCircle_unitToCircle, Path.toCircle_unitToCircle,
        p.toOneSkeleton_faceBoundaryPath])

@[simp]
theorem toRealization_comp_incl :
    p.toRealization.comp C'.realizationIncl = C.realizationIncl.comp p.toOneSkeleton :=
  C'.realizationLift_comp_incl _ _ _

@[simp]
theorem toRealization_vert (v' : C'.graph.V) :
    p.toRealization (C'.realizationVert v') = C.realizationVert (p.mapV v') := by
  change (p.toRealization.comp C'.realizationIncl) (C'.oneSkeletonVert v') = _
  rw [p.toRealization_comp_incl]; simp

@[simp]
theorem toRealization_face (f' : C'.Face) (z : TopCat.disk.{0} 2) :
    p.toRealization (C'.realizationFace f' z) = C.realizationFace (p.mapF f') z :=
  C'.realizationLift_face _ _ _ f' z

/-- Underlying `OneSkeletonMap` of a combinatorial covering map. -/
def toOneSkeletonMap : OneSkeletonMap C' C where
  mapV := p.mapV
  mapE d' := some (p.mapE d')
  mapE_rev d' := by simp [p.mapE_rev]
  src_mapE_eq_some := by rintro d' e h; injection h with he; rw [← he, p.mapE_src]
  tgt_mapE_eq_some := by rintro d' e h; injection h with he; rw [← he, p.mapE_tgt]
  src_eq_tgt_of_mapE_eq_none := by rintro d' h; cases h

/-- Unique dart lift at a vertex `v'` above `src d`. -/
def liftDart (v' : C'.graph.V) (d : C.graph.E) (hv : p.mapV v' = C.graph.src d) :
    {d' : C'.graph.E // C'.graph.src d' = v' ∧ p.mapE d' = d} :=
  let eqv := Equiv.ofBijective _ (p.star_bijective v')
  let s : {d' : C'.graph.E // C'.graph.src d' = v'} := eqv.symm ⟨d, hv.symm⟩
  ⟨s.val, s.property, congrArg Subtype.val (eqv.apply_symm_apply ⟨d, hv.symm⟩)⟩

theorem liftDart_unique {v' : C'.graph.V} {d'₁ d'₂ : C'.graph.E}
    (hs₁ : C'.graph.src d'₁ = v') (hs₂ : C'.graph.src d'₂ = v') (he : p.mapE d'₁ = p.mapE d'₂) :
    d'₁ = d'₂ := by
  have h := (p.star_bijective v').1
    (a₁ := ⟨d'₁, hs₁⟩) (a₂ := ⟨d'₂, hs₂⟩) (Subtype.ext he)
  exact congrArg Subtype.val h

/-- Unique path lift in `C'` of a base path `γ : C.graph.Path u v` starting at `v'` above `u`. -/
def liftPath {C' C : PolygonalComplex.{0, 0, 0}} (p : CoveringMap C' C)
    {u : C.graph.V} :
    ∀ {v : C.graph.V}, C.graph.Path u v → ∀ v' : C'.graph.V,
      p.mapV v' = u → Σ w' : C'.graph.V, C'.graph.Path v' w' × PLift (p.mapV w' = v)
  | _, .nil, v', hv => ⟨v', .nil, ⟨hv⟩⟩
  | _, .cons γ e, v', hv =>
    let res := liftPath p γ v' hv
    let d' := p.liftDart res.1 e.val (res.2.2.down.trans e.property.1.symm)
    ⟨C'.graph.tgt d'.val, res.2.1.cons ⟨d'.val, d'.property.1, rfl⟩,
      ⟨(p.mapE_tgt d'.val).symm.trans ((congrArg C.graph.tgt d'.property.2).trans e.property.2)⟩⟩

private theorem liftPath_darts_map {u v : C.graph.V} (γ : C.graph.Path u v)
    (v' : C'.graph.V) (hv : p.mapV v' = u) :
    (SerreGraph.Path.darts C'.graph (p.liftPath γ v' hv).2.1).map p.mapE =
      SerreGraph.Path.darts C.graph γ := by
  induction γ with
  | nil => rw [liftPath.eq_1, SerreGraph.Path.darts_nil, List.map_nil, SerreGraph.Path.darts_nil]
  | cons γ e ih =>
    rw [liftPath.eq_2]
    dsimp only
    rw [SerreGraph.Path.darts_cons, SerreGraph.Path.darts_cons, List.map_append,
      List.map_singleton, ih, (p.liftDart _ e.val _).property.2]

private theorem liftPath_unique {u' w₁' w₂' : C'.graph.V}
    (P₁ : C'.graph.Path u' w₁') (P₂ : C'.graph.Path u' w₂')
    (h : (SerreGraph.Path.darts C'.graph P₁).map p.mapE =
      (SerreGraph.Path.darts C'.graph P₂).map p.mapE) :
    (⟨w₁', P₁⟩ : Σ w', C'.graph.Path u' w') = ⟨w₂', P₂⟩ := by
  induction P₁ generalizing w₂' with
  | nil =>
    cases P₂ with
    | nil => rfl
    | cons P₂ e₂ =>
      simp only [SerreGraph.Path.darts_nil, SerreGraph.Path.darts_cons, List.map_nil,
        List.map_append, List.map_singleton] at h
      exact absurd h (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm
  | cons P₁ e₁ ih =>
    cases P₂ with
    | nil =>
      simp only [SerreGraph.Path.darts_nil, SerreGraph.Path.darts_cons, List.map_nil,
        List.map_append, List.map_singleton] at h
      exact absurd h (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    | cons P₂ e₂ =>
      simp only [SerreGraph.Path.darts_cons, List.map_append, List.map_singleton] at h
      have hlen : ((SerreGraph.Path.darts C'.graph P₁).map p.mapE).length =
          ((SerreGraph.Path.darts C'.graph P₂).map p.mapE).length := by
        have := congrArg List.length h
        simp only [List.length_append, List.length_singleton] at this
        omega
      have ⟨hinit, hlast⟩ := List.append_inj h hlen
      have hP := ih P₂ hinit
      cases hP
      have he_eq : p.mapE e₁.val = p.mapE e₂.val := List.singleton_injective hlast
      have hd_eq : e₁.val = e₂.val := p.liftDart_unique e₁.property.1 e₂.property.1 he_eq
      have hw_eq : _ = _ :=
        e₁.property.2.symm.trans ((congrArg C'.graph.tgt hd_eq).trans e₂.property.2)
      cases hw_eq
      have he' : e₁ = e₂ := Subtype.ext hd_eq
      rw [he']

private theorem liftPath_comp_fst {u v w : C.graph.V}
    (γ₁ : C.graph.Path u v) (γ₂ : C.graph.Path v w)
    (v' : C'.graph.V) (hv : p.mapV v' = u) :
    (p.liftPath (γ₁.comp γ₂) v' hv).1 =
      (p.liftPath γ₂ (p.liftPath γ₁ v' hv).1 (p.liftPath γ₁ v' hv).2.2.down).1 := by
  have h := p.liftPath_unique (p.liftPath (γ₁.comp γ₂) v' hv).2.1
    ((p.liftPath γ₁ v' hv).2.1.comp
      (p.liftPath γ₂ (p.liftPath γ₁ v' hv).1 (p.liftPath γ₁ v' hv).2.2.down).2.1) (by
        rw [p.liftPath_darts_map, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_comp,
          List.map_append, p.liftPath_darts_map, p.liftPath_darts_map])
  exact congrArg Sigma.fst h

private theorem liftPath_faceBoundary_fst (f : C.Face) (v' : C'.graph.V)
    (hv : p.mapV v' = C.faceBase f) :
    (p.liftPath (C.faceBoundary f) v' hv).1 = v' := by
  obtain ⟨f', ⟨hf', hb⟩, -⟩ := p.face_lift_existsUnique f v' hv
  have h := p.liftPath_unique (p.liftPath (C.faceBoundary f) v' hv).2.1
    ((C'.faceBoundary f').cast hb hb) (by
      rw [p.liftPath_darts_map, SerreGraph.Path.darts_cast, C'.darts_faceBoundary,
        C.darts_faceBoundary, List.map_ofFn]
      have hs : C.sides f = C'.sides f' := by rw [← hf', p.sides_mapF]
      refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
      · simp [hs]
      · simp only [List.getElem_ofFn, Function.comp_apply]
        have hi' : i < C'.sides f' := hs ▸ (by simpa using hi₁)
        have hside := p.side_mapF f' ⟨i, hi'⟩
        rw [hside]
        cases hf'
        rfl)
  exact congrArg Sigma.fst h

private theorem liftPath_end_congr {u v : C.graph.V} (γ : C.graph.Path u v)
    {v'₁ v'₂ : C'.graph.V} (hvv : v'₁ = v'₂) (h₁ : p.mapV v'₁ = u) (h₂ : p.mapV v'₂ = u) :
    (p.liftPath γ v'₁ h₁).1 = (p.liftPath γ v'₂ h₂).1 := by
  subst hvv; rfl

private theorem liftPath_end_eq_of_pathHomotopic {u v : C.graph.V} {γ₁ γ₂ : C.graph.Path u v}
    (h : C.PathHomotopic γ₁ γ₂) (v' : C'.graph.V) (hv : p.mapV v' = u) :
    (p.liftPath γ₁ v' hv).1 = (p.liftPath γ₂ v' hv).1 := by
  induction h generalizing v' with
  | refl _ => rfl
  | symm _ ih => exact (ih v' hv).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ v' hv).trans (ih₂ v' hv)
  | cancel_backtrack r e q =>
    refine (p.liftPath_comp_fst ((r.cons e).cons (Quiver.reverse e)) q v' hv).trans ?_
    refine Eq.trans ?_ (p.liftPath_comp_fst r q v' hv).symm
    refine p.liftPath_end_congr q ?_ _ _
    set w' := (p.liftPath r v' hv).1
    set d' := p.liftDart w' e.val ((p.liftPath r v' hv).2.2.down.trans e.property.1.symm)
    set d'' := p.liftDart (C'.graph.tgt d'.val) (Quiver.reverse e).val
      (((p.mapE_tgt d'.val).symm.trans
        ((congrArg C.graph.tgt d'.property.2).trans e.property.2)).trans
        (Quiver.reverse e).property.1.symm)
    have hrev_eq : d''.val = C'.graph.rev d'.val := by
      apply p.liftDart_unique d''.property.1 (C'.graph.src_rev d'.val)
      rw [d''.property.2, p.mapE_rev, d'.property.2, C.graph.reverse_val]
    change C'.graph.tgt d''.val = w'
    rw [hrev_eq, C'.graph.tgt_rev, d'.property.1]
  | cancel_face f r q =>
    refine (p.liftPath_comp_fst (r.comp (C.faceBoundary f)) q v' hv).trans ?_
    refine Eq.trans ?_ (p.liftPath_comp_fst r q v' hv).symm
    refine p.liftPath_end_congr q ?_ _ _
    exact (p.liftPath_comp_fst r (C.faceBoundary f) v' hv).trans (p.liftPath_faceBoundary_fst f _ _)

private lemma symm_ne_zero {t : I} (ht1 : t ≠ 1) : unitInterval.symm t ≠ 0 :=
  fun h ↦ ht1 (unitInterval.symm_bijective.injective (h.trans unitInterval.symm_one.symm))

private lemma symm_ne_one {t : I} (ht0 : t ≠ 0) : unitInterval.symm t ≠ 1 :=
  fun h ↦ ht0 (unitInterval.symm_bijective.injective (h.trans unitInterval.symm_zero.symm))

private lemma dartPathTop_ne_vert_of_interior (C : PolygonalComplex.{0, 0, 0}) (d : C.graph.E)
    {t : I} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (v : C.graph.V) :
    C.dartPathTop d t ≠ C.oneSkeletonVert v := by
  rcases C.dart_eq_geomEdgeRep_or_rev d with hd | hd
  · rw [hd, C.dartPathTop_geomEdgeRep]
    exact C.oneSkeletonEdge_ne_vert ht0 ht1 v
  · have hr := congrFun (congrArg DFunLike.coe
      (C.dartPathTop_rev (C.geomEdgeRep (C.graph.toGeomEdge d)))) t
    simp only [Path.cast_coe, Path.symm_apply, Function.comp_apply] at hr
    rw [hd, hr, C.dartPathTop_geomEdgeRep]
    exact C.oneSkeletonEdge_ne_vert (symm_ne_zero ht1) (symm_ne_one ht0) v

private lemma realization_trichotomy (C : PolygonalComplex.{0, 0, 0}) (x : C.Realization) :
    (∃ v : C.graph.V, x = C.realizationVert v) ∨
      (∃ (e : C.graph.GeomEdge) (t : I),
        t ≠ 0 ∧ t ≠ 1 ∧ x = C.realizationIncl (C.oneSkeletonEdge e t)) ∨
      ∃ (f : C.Face) (z : TopCat.disk.{0} 2),
        z ∉ Set.range (TopCat.diskBoundaryInclusion.{0} 2) ∧ x = C.realizationFace f z := by
  have fromOne (y : C.OneSkeleton) :
      (∃ v : C.graph.V, C.realizationIncl y = C.realizationVert v) ∨
        (∃ (e : C.graph.GeomEdge) (t : I), t ≠ 0 ∧ t ≠ 1 ∧
          C.realizationIncl y = C.realizationIncl (C.oneSkeletonEdge e t)) := by
    rcases C.oneSkeleton_mem_or_exists_edge y with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · exact Or.inl ⟨v, rfl⟩
    · by_cases ht0 : t = 0
      · subst ht0; exact Or.inl ⟨_, congrArg C.realizationIncl (C.oneSkeletonEdge_zero e)⟩
      · by_cases ht1 : t = 1
        · subst ht1; exact Or.inl ⟨_, congrArg C.realizationIncl (C.oneSkeletonEdge_one e)⟩
        · exact Or.inr ⟨e, t, ht0, ht1, rfl⟩
  rcases C.realization_mem_or_exists_face x with ⟨y, rfl⟩ | ⟨f, z, rfl⟩
  · rcases fromOne y with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · by_cases hz : z ∈ Set.range (TopCat.diskBoundaryInclusion.{0} 2)
    · obtain ⟨s, rfl⟩ := hz
      rw [C.realizationFace_boundary]
      rcases fromOne ((C.faceBoundaryPath f).toCircle (diskBoundaryTwoHomeomorphCircle s))
        with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨f, z, hz, rfl⟩)

private lemma mapV_faceBase {C' C : PolygonalComplex.{0, 0, 0}} (p : CoveringMap C' C)
    (f' : C'.Face) : p.mapV (C'.faceBase f') = C.faceBase (p.mapF f') := by
  rw [C'.faceBase_def, C.faceBase_def, ← p.mapE_src, p.side_mapF]

private lemma realizationFace_base {C : PolygonalComplex.{0, 0, 0}} (f : C.Face) :
    C.realizationFace f
      (TopCat.diskBoundaryInclusion.{0} 2 (diskBoundaryTwoHomeomorphCircle.symm 1)) =
      C.realizationVert (C.faceBase f) := by
  rw [C.realizationFace_boundary, Homeomorph.apply_symm_apply, Path.toCircle_one]

private lemma dart_orient_rep {C' C : PolygonalComplex.{0, 0, 0}} (p : CoveringMap C' C)
    (d : C'.graph.E) {t : I} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    ∃ (d' : C'.graph.E) (s : I), s ≠ 0 ∧ s ≠ 1 ∧ C'.dartPathTop d' s = C'.dartPathTop d t ∧
      p.mapE d' = C.geomEdgeRep (C.graph.toGeomEdge (p.mapE d')) ∧
      C.dartPathTop (p.mapE d) t = C.oneSkeletonEdge (C.graph.toGeomEdge (p.mapE d')) s := by
  rcases C.dart_eq_geomEdgeRep_or_rev (p.mapE d) with h | h
  · refine ⟨d, t, ht0, ht1, rfl, h, ?_⟩
    conv_lhs => rw [h, C.dartPathTop_geomEdgeRep]
  · have hr' := congrFun (congrArg DFunLike.coe (C'.dartPathTop_rev d)) (unitInterval.symm t)
    simp only [Path.cast_coe, Path.symm_apply, Function.comp_apply, unitInterval.symm_symm] at hr'
    have hmap : p.mapE (C'.graph.rev d) = C.geomEdgeRep (C.graph.toGeomEdge (p.mapE d)) := by
      rw [p.mapE_rev]; conv_lhs => rw [h, C.graph.rev_rev]
    have hto : C.graph.toGeomEdge (p.mapE (C'.graph.rev d)) = C.graph.toGeomEdge (p.mapE d) := by
      rw [p.mapE_rev, C.graph.toGeomEdge_rev]
    refine ⟨C'.graph.rev d, unitInterval.symm t, symm_ne_zero ht1, symm_ne_one ht0, hr',
      by rw [hto]; exact hmap, ?_⟩
    have hr := congrFun (congrArg DFunLike.coe
      (C.dartPathTop_rev (C.geomEdgeRep (C.graph.toGeomEdge (p.mapE d))))) t
    simp only [Path.cast_coe, Path.symm_apply, Function.comp_apply] at hr
    rw [hto]
    conv_lhs => rw [h, hr, C.dartPathTop_geomEdgeRep]

private lemma dartPathTop_eq_pair {C' C : PolygonalComplex.{0, 0, 0}} (p : CoveringMap C' C)
    {e₁' e₂' : C'.graph.GeomEdge} {t₁ t₂ : I}
    (ht₁0 : t₁ ≠ 0) (ht₁1 : t₁ ≠ 1) (ht₂0 : t₂ ≠ 0) (ht₂1 : t₂ ≠ 1)
    (h1s : p.toOneSkeleton (C'.oneSkeletonEdge e₁' t₁) =
      p.toOneSkeleton (C'.oneSkeletonEdge e₂' t₂)) :
    ∃ (d₁' d₂' : C'.graph.E) (s : I),
      C'.oneSkeletonEdge e₁' t₁ = C'.dartPathTop d₁' s ∧
      C'.oneSkeletonEdge e₂' t₂ = C'.dartPathTop d₂' s ∧
      p.mapE d₁' = p.mapE d₂' := by
  rw [← C'.dartPathTop_geomEdgeRep e₁' t₁, ← C'.dartPathTop_geomEdgeRep e₂' t₂,
    p.toOneSkeleton_dartPathTop, p.toOneSkeleton_dartPathTop] at h1s
  obtain ⟨d₁', s₁, hs₁0, hs₁1, hEq₁, hrep₁, hC₁⟩ := dart_orient_rep p (C'.geomEdgeRep e₁') ht₁0 ht₁1
  obtain ⟨d₂', s₂, hs₂0, hs₂1, hEq₂, hrep₂, hC₂⟩ := dart_orient_rep p (C'.geomEdgeRep e₂') ht₂0 ht₂1
  rw [hC₁, hC₂] at h1s
  obtain ⟨he, hs⟩ := C.oneSkeletonEdge_eq_of_interior hs₁0 hs₁1 hs₂0 hs₂1 h1s
  subst hs
  refine ⟨d₁', d₂', s₁, (C'.dartPathTop_geomEdgeRep e₁' t₁).symm.trans hEq₁.symm,
    (C'.dartPathTop_geomEdgeRep e₂' t₂).symm.trans hEq₂.symm, ?_⟩
  rw [hrep₁, hrep₂, he]

/-- **Combinatorial coverings induce topological covering maps on CW realizations**: for any
combinatorial covering map `p : CoveringMap C' C` over a path-connected polygonal complex `C`,
`p.toRealization : C'.Realization → C.Realization` is a genuine topological covering map
(`IsCoveringMap p.toRealization`). -/
theorem isCoveringMap_toRealization (hC : C.IsPathConnected) :
    IsCoveringMap p.toRealization := by
  obtain ⟨v₀⟩ := hC.1
  have : PathConnectedSpace C.Realization := C.pathConnectedSpace_realization hC
  let F : Type := {v' : C'.graph.V // p.mapV v' = v₀}
  let _ : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  let actFun (g : C.FundamentalGroup v₀) (v' : F) : F :=
    Quotient.liftOn g
      (fun γ ↦ ⟨(p.liftPath γ.reverse v'.val v'.property).1,
        (p.liftPath γ.reverse v'.val v'.property).2.2.down⟩)
      (fun γ₁ γ₂ h ↦ Subtype.ext
        (p.liftPath_end_eq_of_pathHomotopic h.reverse v'.val v'.property))
  have hact_one : ∀ v' : F, actFun 1 v' = v' := fun v' ↦ rfl
  have hact_mul : ∀ (g₁ g₂ : C.FundamentalGroup v₀) (v' : F),
      actFun (g₁ * g₂) v' = actFun g₁ (actFun g₂ v') := fun g₁ g₂ v' ↦ by
    induction g₁ using Quotient.ind with | _ γ₁ =>
    induction g₂ using Quotient.ind with | _ γ₂ =>
    apply Subtype.ext
    change (p.liftPath (γ₁.comp γ₂).reverse v'.val v'.property).1 =
      (p.liftPath γ₁.reverse (p.liftPath γ₂.reverse v'.val v'.property).1
        (p.liftPath γ₂.reverse v'.val v'.property).2.2.down).1
    rw [Quiver.Path.reverse_comp]
    exact p.liftPath_comp_fst γ₂.reverse γ₁.reverse v'.val v'.property
  let eπ := C.fundamentalGroupRealizationEquiv hC v₀
  let _ : MulAction (_root_.FundamentalGroup C.Realization (C.realizationVert v₀)) F :=
    { smul := fun g v' ↦ actFun (eπ.symm g) v'
      one_smul := fun v' ↦ by
        change actFun (eπ.symm 1) v' = v'; rw [map_one]; exact hact_one v'
      mul_smul := fun g₁ g₂ v' ↦ by
        change actFun (eπ.symm (g₁ * g₂)) v' = actFun (eπ.symm g₁) (actFun (eπ.symm g₂) v')
        rw [map_mul]; exact hact_mul (eπ.symm g₁) (eπ.symm g₂) v' }
  let E := TauCeti.UniversalCover.ActionCover (C.realizationVert v₀) F
  let q : E → C.Realization := TauCeti.UniversalCover.actionCoverProj (C.realizationVert v₀) F
  have hq : IsCoveringMap q := TauCeti.UniversalCover.isCoveringMap_actionCoverProj _ F
  have : T2Space E := hq.t2Space
  let fibEquiv : F ≃ q ⁻¹' {C.realizationVert v₀} :=
    TauCeti.UniversalCover.actionCoverFiberEquiv (C.realizationVert v₀) F
  let vBase (v' : C'.graph.V) : F :=
    let γ : C.graph.Path v₀ (p.mapV v') := (hC.2 v₀ (p.mapV v')).some
    let res := p.liftPath γ.reverse v' rfl
    ⟨res.1, res.2.2.down⟩
  let ΦV (v' : C'.graph.V) : E :=
    let γ : C.graph.Path v₀ (p.mapV v') := (hC.2 v₀ (p.mapV v')).some
    (hq.monodromy (Path.Homotopic.Quotient.mk
      ((C.serrePathToTopPath γ).map C.realizationIncl.continuous)) (fibEquiv (vBase v'))).val
  have hqΦV (v' : C'.graph.V) : q (ΦV v') = C.realizationVert (p.mapV v') :=
    (hq.monodromy _ _).property
  have hΦV_transport : ∀ {u v : C.graph.V} (δ : C.graph.Path u v) (u' : C'.graph.V)
      (hu : p.mapV u' = u),
      hq.monodromy (Path.Homotopic.Quotient.mk
          ((C.serrePathToTopPath δ).map C.realizationIncl.continuous))
        ⟨ΦV u', (hqΦV u').trans (congrArg C.realizationVert hu)⟩ =
      ⟨ΦV (p.liftPath δ u' hu).1,
        (hqΦV _).trans (congrArg C.realizationVert (p.liftPath δ u' hu).2.2.down)⟩ := by
    intro u v δ u' hu
    set γu : C.graph.Path v₀ (p.mapV u') := (hC.2 v₀ (p.mapV u')).some
    set w' := (p.liftPath δ u' hu).1
    set hw' : p.mapV w' = v := (p.liftPath δ u' hu).2.2.down
    set γw : C.graph.Path v₀ (p.mapV w') := (hC.2 v₀ (p.mapV w')).some
    let δ' : C.graph.Path (p.mapV u') (p.mapV w') := δ.cast hu.symm hw'.symm
    let loop : C.graph.Path v₀ v₀ := (γu.comp δ').comp γw.reverse
    have hact_eq : actFun (PathClass.mk loop.reverse) (vBase u') = vBase w' := by
      apply Subtype.ext
      change (p.liftPath loop.reverse.reverse (vBase u').val (vBase u').property).1 =
        (p.liftPath γw.reverse w' rfl).1
      rw [Quiver.Path.reverse_reverse, p.liftPath_comp_fst]
      refine p.liftPath_end_congr γw.reverse ?_ _ _
      rw [p.liftPath_comp_fst]
      have hback : (p.liftPath γu (vBase u').val (vBase u').property).1 = u' := by
        rw [← p.liftPath_comp_fst γu.reverse γu u' rfl]
        exact p.liftPath_end_eq_of_pathHomotopic (PathHomotopic.reverse_comp_self γu) u' rfl
      refine (p.liftPath_end_congr δ' hback _ rfl).trans ?_
      have hcast : ∀ {a b a' b' : C.graph.V} (r : C.graph.Path a b)
          (ha : a = a') (hb : b = b') (x' : C'.graph.V) (hx : p.mapV x' = a'),
          (p.liftPath (r.cast ha hb) x' hx).1 = (p.liftPath r x' (hx.trans ha.symm)).1 := by
        intro _ _ _ _ r ha hb x' hx; subst ha hb; rfl
      exact hcast δ hu.symm hw'.symm u' rfl
    have hloop_mon : hq.monodromy (Path.Homotopic.Quotient.mk
        ((C.serrePathToTopPath loop).map C.realizationIncl.continuous)) (fibEquiv (vBase u')) =
        fibEquiv (vBase w') := by
      let g : _root_.FundamentalGroup C.Realization (C.realizationVert v₀) :=
        _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((C.serrePathToTopPath loop).map C.realizationIncl.continuous))
      have hg_toPath : g.toPath = Path.Homotopic.Quotient.mk
          ((C.serrePathToTopPath loop).map C.realizationIncl.continuous) := rfl
      rw [← hg_toPath, TauCeti.UniversalCover.monodromy_actionCoverFiberEquiv]
      congr 1
      change actFun (eπ.symm g) (vBase u') = vBase w'
      have heπ : eπ (PathClass.mk loop.reverse) = g := by
        rw [C.fundamentalGroupRealizationEquiv_apply, C.toTopFundamentalGroup_mk,
          Quiver.Path.reverse_reverse]
      rw [← heπ, MulEquiv.symm_apply_apply]
      exact hact_eq
    have htrans : (Path.Homotopic.Quotient.mk
        ((C.serrePathToTopPath γu).map C.realizationIncl.continuous)).trans
        ((Path.Homotopic.Quotient.mk
          ((C.serrePathToTopPath δ).map C.realizationIncl.continuous)).cast
            (congrArg C.realizationVert hu) (congrArg C.realizationVert hw')) =
        (Path.Homotopic.Quotient.mk
          ((C.serrePathToTopPath loop).map C.realizationIncl.continuous)).trans
        (Path.Homotopic.Quotient.mk
          ((C.serrePathToTopPath γw).map C.realizationIncl.continuous)) := by
      have hcast_eq : ∀ {a b a' b' : C.graph.V} (r : C.graph.Path a b) (ha : a = a') (hb : b = b'),
          (Path.Homotopic.Quotient.mk
            ((C.serrePathToTopPath r).map C.realizationIncl.continuous)).cast
              (congrArg C.realizationVert ha.symm) (congrArg C.realizationVert hb.symm) =
          Path.Homotopic.Quotient.mk
            ((C.serrePathToTopPath (r.cast ha hb)).map C.realizationIncl.continuous) := by
        intro _ _ _ _ r ha hb; subst ha hb; rfl
      rw [hcast_eq δ hu.symm hw'.symm]
      refine Quotient.sound ?_
      have hL := (C.serrePathToTopPath_comp γu δ').map C.realizationIncl
      have hR := (C.serrePathToTopPath_comp loop γw).map C.realizationIncl
      have hhom : C.PathHomotopic (γu.comp δ') (loop.comp γw) := by
        dsimp only [loop]
        rw [Quiver.Path.comp_assoc]
        exact (PathHomotopic.comp_left (γu.comp δ') (PathHomotopic.reverse_comp_self γw)).symm
      have htop := C.serrePathToTopPath_map_homotopic_of_pathHomotopic hhom
      rw [Path.map_trans] at hL hR
      exact hL.symm.trans (htop.trans hR)
    have hmon := congrArg (fun q' ↦ hq.monodromy q' (fibEquiv (vBase u'))) htrans
    rw [hq.monodromy_trans_apply, hq.monodromy_trans_apply, hloop_mon] at hmon
    have hcast_mon : ∀ {a b a' b' : C.Realization} (γ : Path.Homotopic.Quotient a b)
        (ha : a' = a) (hb : b' = b) (e : q ⁻¹' {a'}) (e₀ : q ⁻¹' {a}) (he : e.val = e₀.val),
        (hq.monodromy (γ.cast ha hb) e).val = (hq.monodromy γ e₀).val := by
      intro a b a' b' γ ha hb e e₀ he
      subst ha hb
      have he' : e = e₀ := Subtype.ext he
      subst he'
      have hcast_refl : γ.cast rfl rfl = γ := by induction γ using Quotient.ind with | _ _ => rfl
      rw [hcast_refl]
    apply Subtype.ext
    have := congrArg Subtype.val hmon
    rw [hcast_mon _ (congrArg C.realizationVert hu) (congrArg C.realizationVert hw')
      _ ⟨ΦV u', (hqΦV u').trans (congrArg C.realizationVert hu)⟩ rfl] at this
    exact this
  let ΦE (d' : C'.graph.E) : Path (ΦV (C'.graph.src d')) (ΦV (C'.graph.tgt d')) :=
    let γd : C(I, C.Realization) :=
      ⟨fun t ↦ C.realizationIncl (C.dartPathTop (p.mapE d') t),
        C.realizationIncl.continuous.comp (C.dartPathTop (p.mapE d')).continuous⟩
    have h0 : γd 0 = q (ΦV (C'.graph.src d')) := by
      change C.realizationIncl (C.dartPathTop (p.mapE d') 0) = _
      rw [(C.dartPathTop (p.mapE d')).source, hqΦV, p.mapE_src]
    let Γ := hq.liftPath γd (ΦV (C'.graph.src d')) h0
    { toFun := Γ
      continuous_toFun := Γ.continuous
      source' := hq.liftPath_zero γd (ΦV (C'.graph.src d')) h0
      target' := by
        have hstep := hΦV_transport (C.graph.dart (p.mapE d')).toPath (C'.graph.src d')
          (p.mapE_src d').symm
        have hlift_tgt : (p.liftPath (C.graph.dart (p.mapE d')).toPath (C'.graph.src d')
            (p.mapE_src d').symm).1 = C'.graph.tgt d' := by
          rw [show (C.graph.dart (p.mapE d')).toPath = Quiver.Path.nil.cons _ from rfl,
            liftPath.eq_2]
          dsimp only
          have hnil : (p.liftPath Quiver.Path.nil (C'.graph.src d') (p.mapE_src d').symm).1 =
              C'.graph.src d' := congrArg Sigma.fst (liftPath.eq_1 p _ _)
          set lifted := p.liftDart (p.liftPath Quiver.Path.nil (C'.graph.src d')
            (p.mapE_src d').symm).1 (C.graph.dart (p.mapE d')).val _
          have hd_eq : lifted.val = d' :=
            p.liftDart_unique (lifted.property.1.trans hnil) rfl
              (lifted.property.2.trans (C.graph.dart_val (p.mapE d')))
          change C'.graph.tgt lifted.val = _
          rw [hd_eq]
        have hpath_hom : ((C.serrePathToTopPath (C.graph.dart (p.mapE d')).toPath).map
            C.realizationIncl.continuous).Homotopic
            ((C.dartPathTop (p.mapE d')).map C.realizationIncl.continuous) := by
          rw [show (C.graph.dart (p.mapE d')).toPath = Quiver.Path.nil.cons _ from rfl,
            C.serrePathToTopPath_cons, C.serrePathToTopPath_nil, Path.map_trans]
          refine (Path.Homotopic.refl_trans _).trans ?_
          have heq : ((C.dartPathTop (C.graph.dart (p.mapE d')).val).cast
              (congrArg C.oneSkeletonVert (C.graph.dart (p.mapE d')).property.1.symm)
              (congrArg C.oneSkeletonVert (C.graph.dart (p.mapE d')).property.2.symm)).map
              C.realizationIncl.continuous =
              (C.dartPathTop (p.mapE d')).map C.realizationIncl.continuous := by
            ext t
            have hdval : (C.graph.dart (p.mapE d')).val = p.mapE d' :=
              C.graph.dart_val (p.mapE d')
            change C.realizationIncl (C.dartPathTop (C.graph.dart (p.mapE d')).val t) = _
            rw [hdval]
            rfl
          rw [heq]
        have hmon_eq : (hq.monodromy (Path.Homotopic.Quotient.mk
            ((C.dartPathTop (p.mapE d')).map C.realizationIncl.continuous))
            ⟨ΦV (C'.graph.src d'),
              (hqΦV _).trans (congrArg C.realizationVert (p.mapE_src d').symm)⟩).val =
            Γ 1 := rfl
        have hstep_val := congrArg Subtype.val hstep
        dsimp only at hstep_val
        have hsub : ∀ {a b : C.Realization} (γ₁ γ₂ : Path.Homotopic.Quotient a b)
            (hγ : γ₁ = γ₂) (e₁ e₂ : q ⁻¹' {a}) (he : e₁.val = e₂.val),
            (hq.monodromy γ₁ e₁).val = (hq.monodromy γ₂ e₂).val := by
          intro _ _ γ₁ γ₂ hγ e₁ e₂ he; subst hγ; rw [Subtype.ext he]
        have hmon2 := hsub _ _ (Quotient.sound hpath_hom)
          ⟨ΦV (C'.graph.src d'),
            (hqΦV _).trans (congrArg C.realizationVert (p.mapE_src d').symm)⟩
          ⟨ΦV (C'.graph.src d'),
            (hqΦV _).trans (congrArg C.realizationVert (p.mapE_src d').symm)⟩ rfl
        rw [hlift_tgt] at hstep_val
        exact hmon_eq.symm.trans (hmon2.symm.trans hstep_val) }
  have hΦE_rev (d' : C'.graph.E) (t : I) :
      ΦE (C'.graph.rev d') t = ΦE d' (unitInterval.symm t) := by
    have hcomp : q ∘ (fun s : I ↦ ΦE d' (unitInterval.symm s)) =
        fun s : I ↦ C.realizationIncl (C.dartPathTop (p.mapE (C'.graph.rev d')) s) := by
      funext s
      have h0d : C.realizationIncl (C.dartPathTop (p.mapE d') 0) = q (ΦV (C'.graph.src d')) := by
        rw [(C.dartPathTop (p.mapE d')).source, hqΦV, p.mapE_src]
      change q (hq.liftPath ⟨fun r ↦ C.realizationIncl (C.dartPathTop (p.mapE d') r),
        C.realizationIncl.continuous.comp (C.dartPathTop (p.mapE d')).continuous⟩
        (ΦV (C'.graph.src d')) h0d (unitInterval.symm s)) = _
      have hl := congrFun (hq.liftPath_lifts
        ⟨fun r ↦ C.realizationIncl (C.dartPathTop (p.mapE d') r),
          C.realizationIncl.continuous.comp (C.dartPathTop (p.mapE d')).continuous⟩
        (ΦV (C'.graph.src d')) h0d) (unitInterval.symm s)
      refine hl.trans ?_
      have hr := congrFun (congrArg DFunLike.coe (C.dartPathTop_rev (p.mapE d'))) s
      simp only [Path.cast_coe, Path.symm_apply] at hr
      rw [p.mapE_rev, hr]
      rfl
    have hzero : ΦE d' (unitInterval.symm 0) = ΦV (C'.graph.src (C'.graph.rev d')) := by
      rw [unitInterval.symm_zero, (ΦE d').target, C'.graph.src_rev]
    have h0r : C.realizationIncl (C.dartPathTop (p.mapE (C'.graph.rev d')) 0) =
        q (ΦV (C'.graph.src (C'.graph.rev d'))) := by
      rw [(C.dartPathTop (p.mapE (C'.graph.rev d'))).source, hqΦV, p.mapE_src]
    have heq : (fun s : I ↦ ΦE d' (unitInterval.symm s)) =
        hq.liftPath ⟨fun s ↦ C.realizationIncl (C.dartPathTop (p.mapE (C'.graph.rev d')) s),
          C.realizationIncl.continuous.comp (C.dartPathTop _).continuous⟩
          (ΦV (C'.graph.src (C'.graph.rev d'))) h0r :=
      (hq.eq_liftPath_iff h0r).mpr
        ⟨(ΦE d').continuous.comp unitInterval.continuous_symm, hcomp, hzero⟩
    exact (congrFun heq t).symm
  let Φ₁ : C(C'.OneSkeleton, E) := C'.oneSkeletonLift ΦV ΦE hΦE_rev
  have hqΦ₁ : (⟨q, hq.continuous⟩ : C(E, C.Realization)).comp Φ₁ =
      C.realizationIncl.comp p.toOneSkeleton := by
    apply C'.oneSkeleton_hom_ext
    · intro v'
      change q (Φ₁ (C'.oneSkeletonVert v')) =
        C.realizationIncl (p.toOneSkeleton (C'.oneSkeletonVert v'))
      rw [C'.oneSkeletonLift_vert, p.toOneSkeleton_vert, hqΦV]
    · intro d' t
      change q (Φ₁ (C'.dartPathTop d' t)) =
        C.realizationIncl (p.toOneSkeleton (C'.dartPathTop d' t))
      rw [C'.oneSkeletonLift_dartPathTop, p.toOneSkeleton_dartPathTop]
      have h0d : C.realizationIncl (C.dartPathTop (p.mapE d') 0) = q (ΦV (C'.graph.src d')) := by
        rw [(C.dartPathTop (p.mapE d')).source, hqΦV, p.mapE_src]
      exact congrFun (hq.liftPath_lifts
        ⟨fun r ↦ C.realizationIncl (C.dartPathTop (p.mapE d') r),
          C.realizationIncl.continuous.comp (C.dartPathTop (p.mapE d')).continuous⟩
        (ΦV (C'.graph.src d')) h0d) t
  have hΦ_face : ∀ f' : C'.Face, ∃ F' : TopCat.disk.{0} 2 ⟶ TopCat.of E,
      TopCat.diskBoundaryInclusion.{0} 2 ≫ F' = C'.faceAttachingMap f' ≫ TopCat.ofHom Φ₁ ∧
      ∀ z : TopCat.disk.{0} 2, q (F' z) = C.realizationFace (p.mapF f') z := by
    intro f'
    let b₀ : TopCat.diskBoundary.{0} 2 := diskBoundaryTwoHomeomorphCircle.symm 1
    let z₀ : TopCat.disk.{0} 2 := TopCat.diskBoundaryInclusion.{0} 2 b₀
    let e₀ : E := Φ₁ (C'.faceAttachingMap f' b₀)
    have he₀ : q e₀ = C.realizationFace (p.mapF f') z₀ := by
      have hq1 := congrFun (congrArg DFunLike.coe hqΦ₁) (C'.faceAttachingMap f' b₀)
      refine hq1.trans ?_
      change C.realizationIncl (p.toOneSkeleton (C'.faceAttachingMap f' b₀)) = _
      rw [C.realizationFace_boundary, C'.faceAttachingMap_apply]
      obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (diskBoundaryTwoHomeomorphCircle b₀)
      rw [← ht, Path.toCircle_unitToCircle, Path.toCircle_unitToCircle,
        p.toOneSkeleton_faceBoundaryPath]
    let baseMap : C(Metric.closedBall (0 : ℂ) 1, C.Realization) :=
      (C.realizationFace (p.mapF f')).comp
        ⟨diskTwoHomeomorphComplexClosedBall.symm,
          diskTwoHomeomorphComplexClosedBall.symm.continuous⟩
    let w₀ : Metric.closedBall (0 : ℂ) 1 := diskTwoHomeomorphComplexClosedBall z₀
    have hw₀ : baseMap w₀ = q e₀ := by
      change C.realizationFace (p.mapF f') (diskTwoHomeomorphComplexClosedBall.symm
        (diskTwoHomeomorphComplexClosedBall z₀)) = q e₀
      rw [Homeomorph.symm_apply_apply, he₀]
    obtain ⟨liftB, ⟨hliftB_0, hliftB_comp⟩, -⟩ :=
      hq.existsUnique_continuousMap_lifts_of_convex (convex_closedBall (0 : ℂ) 1)
        baseMap w₀ e₀ hw₀.symm
    let F' : C(TopCat.disk.{0} 2, E) :=
      liftB.comp ⟨diskTwoHomeomorphComplexClosedBall, diskTwoHomeomorphComplexClosedBall.continuous⟩
    have hqF' (z : TopCat.disk.{0} 2) : q (F' z) = C.realizationFace (p.mapF f') z := by
      have h1 := congrFun hliftB_comp (diskTwoHomeomorphComplexClosedBall z)
      refine h1.trans ?_
      change C.realizationFace (p.mapF f') (diskTwoHomeomorphComplexClosedBall.symm
        (diskTwoHomeomorphComplexClosedBall z)) = _
      rw [Homeomorph.symm_apply_apply]
    refine ⟨TopCat.ofHom F', ?_, hqF'⟩
    ext s
    have hconnS : PreconnectedSpace (TopCat.diskBoundary.{0} 2) :=
      diskBoundaryTwoHomeomorphCircle.symm.surjective.denseRange.preconnectedSpace
        diskBoundaryTwoHomeomorphCircle.symm.continuous
    have heq_lifts : (fun x : TopCat.diskBoundary.{0} 2 ↦
        F' (TopCat.diskBoundaryInclusion.{0} 2 x)) =
        (fun x : TopCat.diskBoundary.{0} 2 ↦ Φ₁ (C'.faceAttachingMap f' x)) := by
      refine hq.eq_of_comp_eq
        (F'.continuous.comp (TopCat.diskBoundaryInclusion.{0} 2).hom.continuous)
        (Φ₁.continuous.comp (C'.faceAttachingMap f').hom.continuous) ?_ b₀ ?_
      · funext x
        change q (F' (TopCat.diskBoundaryInclusion.{0} 2 x)) =
          q (Φ₁ (C'.faceAttachingMap f' x))
        rw [hqF', C.realizationFace_boundary]
        have hq1 : q (Φ₁ (C'.faceAttachingMap f' x)) =
            C.realizationIncl (p.toOneSkeleton (C'.faceAttachingMap f' x)) :=
          congrFun (congrArg DFunLike.coe hqΦ₁) (C'.faceAttachingMap f' x)
        rw [hq1, C'.faceAttachingMap_apply]
        obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (diskBoundaryTwoHomeomorphCircle x)
        rw [← ht, Path.toCircle_unitToCircle, Path.toCircle_unitToCircle,
          p.toOneSkeleton_faceBoundaryPath]
      · exact hliftB_0
    exact congrFun heq_lifts s
  choose F' hF'_bdry hF'_proj using hΦ_face
  let Φ : C(C'.Realization, E) := C'.realizationLift Φ₁ F' hF'_bdry
  have hqΦ : (⟨q, hq.continuous⟩ : C(E, C.Realization)).comp Φ = p.toRealization := by
    apply C'.realization_hom_ext
    · intro x
      change q ((Φ.comp C'.realizationIncl) x) = (p.toRealization.comp C'.realizationIncl) x
      rw [C'.realizationLift_comp_incl, p.toRealization_comp_incl]
      exact congrFun (congrArg DFunLike.coe hqΦ₁) x
    · intro f' z
      change q (Φ (C'.realizationFace f' z)) = p.toRealization (C'.realizationFace f' z)
      rw [C'.realizationLift_face, p.toRealization_face]
      exact hF'_proj f' z
  -- Step 3: Prove `Φ` is bijective.
  -- First, `ΦV` induces a bijection `{v' // p.mapV v' = v} ≃ q ⁻¹' {C.realizationVert v}`.
  have hΦV_bij : ∀ v : C.graph.V,
      Function.Bijective (fun v' : {v' : C'.graph.V // p.mapV v' = v} ↦
        (⟨ΦV v'.val, (hqΦV v'.val).trans (congrArg C.realizationVert v'.property)⟩ :
          q ⁻¹' {C.realizationVert v})) := by
    intro v
    set γv : C.graph.Path v₀ v := (hC.2 v₀ v).some
    let monE : q ⁻¹' {C.realizationVert v₀} ≃ q ⁻¹' {C.realizationVert v} :=
      TauCeti.coveringFiberEquiv hq (Path.Homotopic.Quotient.mk
        ((C.serrePathToTopPath γv).map C.realizationIncl.continuous))
    let liftE : F ≃ {v' : C'.graph.V // p.mapV v' = v} :=
      { toFun u' := ⟨(p.liftPath γv u'.val u'.property).1,
          (p.liftPath γv u'.val u'.property).2.2.down⟩
        invFun v' := ⟨(p.liftPath γv.reverse v'.val v'.property).1,
          (p.liftPath γv.reverse v'.val v'.property).2.2.down⟩
        left_inv u' := Subtype.ext <| by
          dsimp only; rw [← p.liftPath_comp_fst]
          exact p.liftPath_end_eq_of_pathHomotopic
            (PathHomotopic.comp_reverse_self γv) u'.val u'.property
        right_inv v' := Subtype.ext <| by
          dsimp only; rw [← p.liftPath_comp_fst]
          exact p.liftPath_end_eq_of_pathHomotopic
            (PathHomotopic.reverse_comp_self γv) v'.val v'.property }
    have hcomm : (fun v' : {v' : C'.graph.V // p.mapV v' = v} ↦
        (⟨ΦV v'.val, (hqΦV v'.val).trans (congrArg C.realizationVert v'.property)⟩ :
          q ⁻¹' {C.realizationVert v})) ∘ liftE = monE ∘ fibEquiv := by
      funext u'
      have htr := hΦV_transport γv u'.val u'.property
      have h0 : ΦV u'.val = (fibEquiv u').val := by
        -- Directly from definition of `ΦV u'`:
        set γ0 : C.graph.Path v₀ (p.mapV u'.val) := (hC.2 v₀ (p.mapV u'.val)).some
        have h0eq : ΦV u'.val = (hq.monodromy (Path.Homotopic.Quotient.mk
            ((C.serrePathToTopPath (γ0.cast rfl u'.property)).map
              C.realizationIncl.continuous)) (fibEquiv (vBase u'.val))).val := by
          dsimp only [ΦV]
          have hc : ∀ {a b b' : C.graph.V} (r : C.graph.Path a b) (hb : b = b')
              (e : q ⁻¹' {C.realizationVert a}),
              (hq.monodromy (Path.Homotopic.Quotient.mk
                ((C.serrePathToTopPath (r.cast rfl hb)).map
                  C.realizationIncl.continuous)) e).val =
              (hq.monodromy (Path.Homotopic.Quotient.mk
                ((C.serrePathToTopPath r).map C.realizationIncl.continuous)) e).val := by
            intro _ _ _ r hb e; subst hb; rfl
          exact (hc γ0 u'.property _).symm
        rw [h0eq]
        let g0 : _root_.FundamentalGroup C.Realization (C.realizationVert v₀) :=
          _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            ((C.serrePathToTopPath (γ0.cast rfl u'.property)).map
              C.realizationIncl.continuous))
        have hg0 : g0.toPath = Path.Homotopic.Quotient.mk
            ((C.serrePathToTopPath (γ0.cast rfl u'.property)).map
              C.realizationIncl.continuous) := rfl
        rw [← hg0, TauCeti.UniversalCover.monodromy_actionCoverFiberEquiv]
        refine congrArg (fun x ↦ (fibEquiv x).val) ?_
        change actFun (eπ.symm g0) (vBase u'.val) = u'
        have heπ0 : eπ (PathClass.mk (γ0.cast rfl u'.property).reverse) = g0 := by
          rw [C.fundamentalGroupRealizationEquiv_apply, C.toTopFundamentalGroup_mk,
            Quiver.Path.reverse_reverse]
        rw [← heπ0, MulEquiv.symm_apply_apply]
        apply Subtype.ext
        change (p.liftPath (γ0.cast rfl u'.property).reverse.reverse
          (vBase u'.val).val (vBase u'.val).property).1 = u'.val
        rw [Quiver.Path.reverse_reverse]
        have hcast : ∀ {a b b' : C.graph.V} (r : C.graph.Path a b) (hb : b = b')
            (x' : C'.graph.V) (hx : p.mapV x' = a),
            (p.liftPath (r.cast rfl hb) x' hx).1 = (p.liftPath r x' hx).1 := by
          intro _ _ _ r hb x' hx; subst hb; rfl
        rw [hcast γ0 u'.property, ← p.liftPath_comp_fst γ0.reverse γ0 u'.val rfl]
        exact p.liftPath_end_eq_of_pathHomotopic
          (PathHomotopic.reverse_comp_self γ0) u'.val rfl
      have hfib : (⟨ΦV u'.val, (hqΦV u'.val).trans (congrArg C.realizationVert u'.property)⟩ :
          q ⁻¹' {C.realizationVert v₀}) = fibEquiv u' := Subtype.ext h0
      rw [hfib] at htr
      refine Subtype.ext ?_
      change ΦV (liftE u').val = (monE (fibEquiv u')).val
      rw [TauCeti.coveringFiberEquiv_apply hq]; exact (congrArg Subtype.val htr).symm
    have hbij : Function.Bijective ((monE ∘ fibEquiv) ∘ liftE.symm) :=
      (monE.bijective.comp fibEquiv.bijective).comp liftE.symm.bijective
    have hfun : (fun v' : {v' : C'.graph.V // p.mapV v' = v} ↦
        (⟨ΦV v'.val, (hqΦV v'.val).trans (congrArg C.realizationVert v'.property)⟩ :
          q ⁻¹' {C.realizationVert v})) = (monE ∘ fibEquiv) ∘ liftE.symm := by
      funext v'
      have hv := congrFun hcomm (liftE.symm v')
      dsimp only [Function.comp_apply] at hv ⊢; rwa [liftE.apply_symm_apply] at hv
    rw [hfun]; exact hbij
  -- Now prove `Φ` is bijective by decomposing `C.Realization` into 0-, 1-, and 2-cells.
  have hΦ_dart : ∀ (d' : C'.graph.E) (t : I),
      Φ (C'.realizationIncl (C'.dartPathTop d' t)) = ΦE d' t := fun d' t ↦ by
    change (Φ.comp C'.realizationIncl) (C'.dartPathTop d' t) = _
    rw [C'.realizationLift_comp_incl, C'.oneSkeletonLift_dartPathTop]
  have hΦ_vert : ∀ v' : C'.graph.V, Φ (C'.realizationVert v') = ΦV v' := fun v' ↦ by
    change (Φ.comp C'.realizationIncl) (C'.oneSkeletonVert v') = _
    rw [C'.realizationLift_comp_incl, C'.oneSkeletonLift_vert]
  have hΦ_face : ∀ (f' : C'.Face) (z : TopCat.disk.{0} 2),
      Φ (C'.realizationFace f' z) = F' f' z := fun f' z ↦ C'.realizationLift_face _ _ _ f' z
  let b₀D : TopCat.diskBoundary.{0} 2 := diskBoundaryTwoHomeomorphCircle.symm 1
  let z₀D : TopCat.disk.{0} 2 := TopCat.diskBoundaryInclusion.{0} 2 b₀D
  have hF'_base : ∀ f' : C'.Face, F' f' z₀D = ΦV (C'.faceBase f') := fun f' ↦ by
    rw [← hΦ_face, realizationFace_base, hΦ_vert]
  have hPreconnD2 : PreconnectedSpace (TopCat.disk.{0} 2) :=
    have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    diskTwoHomeomorphComplexClosedBall.symm.surjective.denseRange.preconnectedSpace
      diskTwoHomeomorphComplexClosedBall.symm.continuous
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro x₁ x₂ hx
      have hp_eq : p.toRealization x₁ = p.toRealization x₂ := by
        have h1 := congrFun (congrArg DFunLike.coe hqΦ) x₁
        have h2 := congrFun (congrArg DFunLike.coe hqΦ) x₂
        exact h1.symm.trans ((congrArg q hx).trans h2)
      rcases realization_trichotomy C' x₁ with
          ⟨v₁', rfl⟩ | ⟨e₁', t₁, ht₁0, ht₁1, rfl⟩ | ⟨f₁', z₁, hz₁, rfl⟩ <;>
        rcases realization_trichotomy C' x₂ with
          ⟨v₂', rfl⟩ | ⟨e₂', t₂, ht₂0, ht₂1, rfl⟩ | ⟨f₂', z₂, hz₂, rfl⟩
      · -- Both vertices
        rw [p.toRealization_vert, p.toRealization_vert] at hp_eq
        have hv : p.mapV v₁' = p.mapV v₂' := C.realizationVert_injective hp_eq
        rw [hΦ_vert, hΦ_vert] at hx
        exact congrArg C'.realizationVert (congrArg Subtype.val
          ((hΦV_bij _).1 (a₁ := ⟨v₁', hv⟩) (a₂ := ⟨v₂', rfl⟩) (Subtype.ext hx)))
      · -- Vertex vs interior 1-cell
        rw [p.toRealization_vert, ← C'.dartPathTop_geomEdgeRep e₂' t₂] at hp_eq
        change _ = (p.toRealization.comp C'.realizationIncl) _ at hp_eq
        rw [p.toRealization_comp_incl] at hp_eq
        simp only [ContinuousMap.comp_apply, p.toOneSkeleton_dartPathTop] at hp_eq
        exact absurd (C.isClosedEmbedding_realizationIncl.injective hp_eq).symm
          (dartPathTop_ne_vert_of_interior C _ ht₂0 ht₂1 _)
      · -- Vertex vs interior 2-cell
        rw [p.toRealization_vert, p.toRealization_face] at hp_eq
        exact absurd hp_eq.symm (C.realizationFace_ne_incl hz₂ _)
      · -- Interior 1-cell vs vertex
        rw [p.toRealization_vert, ← C'.dartPathTop_geomEdgeRep e₁' t₁] at hp_eq
        change (p.toRealization.comp C'.realizationIncl) _ = _ at hp_eq
        rw [p.toRealization_comp_incl] at hp_eq
        simp only [ContinuousMap.comp_apply, p.toOneSkeleton_dartPathTop] at hp_eq
        exact absurd (C.isClosedEmbedding_realizationIncl.injective hp_eq)
          (dartPathTop_ne_vert_of_interior C _ ht₁0 ht₁1 _)
      · -- Both interior 1-cells
        have h1s : p.toOneSkeleton (C'.oneSkeletonEdge e₁' t₁) =
            p.toOneSkeleton (C'.oneSkeletonEdge e₂' t₂) := by
          apply C.isClosedEmbedding_realizationIncl.injective
          change (p.toRealization.comp C'.realizationIncl) _ =
            (p.toRealization.comp C'.realizationIncl) _ at hp_eq
          simpa [p.toRealization_comp_incl] using hp_eq
        obtain ⟨d₁', d₂', s, hEq₁, hEq₂, hmapE⟩ :=
          dartPathTop_eq_pair p ht₁0 ht₁1 ht₂0 ht₂1 h1s
        have hlift_eq : (ΦE d₁' : I → E) = ΦE d₂' := by
          refine hq.eq_of_comp_eq (ΦE d₁').continuous (ΦE d₂').continuous ?_ s ?_
          · funext r
            let γ1 : C(I, C.Realization) :=
              ⟨fun t ↦ C.realizationIncl (C.dartPathTop (p.mapE d₁') t),
                C.realizationIncl.continuous.comp (C.dartPathTop _).continuous⟩
            let γ2 : C(I, C.Realization) :=
              ⟨fun t ↦ C.realizationIncl (C.dartPathTop (p.mapE d₂') t),
                C.realizationIncl.continuous.comp (C.dartPathTop _).continuous⟩
            have h0d1 : γ1 0 = q (ΦV (C'.graph.src d₁')) := by
              change C.realizationIncl (C.dartPathTop (p.mapE d₁') 0) = _
              rw [(C.dartPathTop (p.mapE d₁')).source, hqΦV, p.mapE_src]
            have h0d2 : γ2 0 = q (ΦV (C'.graph.src d₂')) := by
              change C.realizationIncl (C.dartPathTop (p.mapE d₂') 0) = _
              rw [(C.dartPathTop (p.mapE d₂')).source, hqΦV, p.mapE_src]
            change (q ∘ hq.liftPath γ1 (ΦV (C'.graph.src d₁')) h0d1) r =
              (q ∘ hq.liftPath γ2 (ΦV (C'.graph.src d₂')) h0d2) r
            rw [hq.liftPath_lifts γ1 (ΦV (C'.graph.src d₁')) h0d1,
              hq.liftPath_lifts γ2 (ΦV (C'.graph.src d₂')) h0d2]
            change C.realizationIncl (C.dartPathTop (p.mapE d₁') r) =
              C.realizationIncl (C.dartPathTop (p.mapE d₂') r)
            rw [hmapE]
          · rw [← hΦ_dart d₁' s, ← hΦ_dart d₂' s, ← hEq₁, ← hEq₂]
            exact hx
        have hsrc_Φ : ΦV (C'.graph.src d₁') = ΦV (C'.graph.src d₂') := by
          have h0 := congrFun hlift_eq 0
          rwa [(ΦE d₁').source, (ΦE d₂').source] at h0
        have hsrc_v : C'.graph.src d₁' = C'.graph.src d₂' := by
          have hmv : p.mapV (C'.graph.src d₁') = p.mapV (C'.graph.src d₂') := by
            rw [← p.mapE_src, ← p.mapE_src, hmapE]
          exact congrArg Subtype.val ((hΦV_bij (p.mapV (C'.graph.src d₂'))).1
            (a₁ := ⟨C'.graph.src d₁', hmv⟩) (a₂ := ⟨C'.graph.src d₂', rfl⟩)
            (Subtype.ext hsrc_Φ))
        have hd_eq : d₁' = d₂' := p.liftDart_unique hsrc_v rfl hmapE
        rw [hEq₁, hEq₂, hd_eq]
      · -- Interior 1-cell vs interior 2-cell
        rw [p.toRealization_face] at hp_eq
        change (p.toRealization.comp C'.realizationIncl) _ = _ at hp_eq
        rw [p.toRealization_comp_incl] at hp_eq
        exact absurd hp_eq.symm (C.realizationFace_ne_incl hz₂ _)
      · -- Interior 2-cell vs vertex
        rw [p.toRealization_vert, p.toRealization_face] at hp_eq
        exact absurd hp_eq (C.realizationFace_ne_incl hz₁ _)
      · -- Interior 2-cell vs interior 1-cell
        rw [p.toRealization_face] at hp_eq
        change _ = (p.toRealization.comp C'.realizationIncl) _ at hp_eq
        rw [p.toRealization_comp_incl] at hp_eq
        exact absurd hp_eq (C.realizationFace_ne_incl hz₁ _)
      · -- Both interior 2-cells
        rw [p.toRealization_face, p.toRealization_face] at hp_eq
        obtain ⟨hf_map, hz_eq⟩ := C.realizationFace_eq_of_interior hz₁ hz₂ hp_eq
        subst hz_eq
        rw [hΦ_face, hΦ_face] at hx
        have hF_eq : (F' f₁' : TopCat.disk.{0} 2 → E) = F' f₂' := by
          refine hq.eq_of_comp_eq (F' f₁').hom.continuous (F' f₂').hom.continuous ?_ z₁ hx
          funext z
          change q (F' f₁' z) = q (F' f₂' z)
          rw [hF'_proj f₁' z, hF'_proj f₂' z, hf_map]
        have hbase_Φ : ΦV (C'.faceBase f₁') = ΦV (C'.faceBase f₂') := by
          rw [← hF'_base f₁', ← hF'_base f₂', congrFun hF_eq z₀D]
        have hbase_v : C'.faceBase f₁' = C'.faceBase f₂' := by
          have hmv : p.mapV (C'.faceBase f₁') = p.mapV (C'.faceBase f₂') := by
            rw [p.mapV_faceBase f₁', p.mapV_faceBase f₂', hf_map]
          exact congrArg Subtype.val ((hΦV_bij (p.mapV (C'.faceBase f₂'))).1
            (a₁ := ⟨C'.faceBase f₁', hmv⟩) (a₂ := ⟨C'.faceBase f₂', rfl⟩)
            (Subtype.ext hbase_Φ))
        obtain ⟨f', -, hf'_uniq⟩ :=
          p.face_lift_existsUnique (p.mapF f₂') (C'.faceBase f₂') (p.mapV_faceBase f₂')
        have hf_eq : f₁' = f₂' :=
          (hf'_uniq f₁' ⟨hf_map, hbase_v⟩).trans (hf'_uniq f₂' ⟨rfl, rfl⟩).symm
        rw [hf_eq]
    · -- Surjectivity of `Φ`:
      intro e
      rcases realization_trichotomy C (q e) with
          ⟨v, hqe⟩ | ⟨geomE, t, -, -, hqe⟩ | ⟨f, z, -, hqe⟩
      · obtain ⟨⟨v', hv'⟩, hΦv⟩ := (hΦV_bij v).2 ⟨e, hqe⟩
        exact ⟨C'.realizationVert v', (hΦ_vert v').trans (congrArg Subtype.val hΦv)⟩
      · set d := C.geomEdgeRep geomE
        let γd : C(I, C.Realization) :=
          ⟨fun s ↦ C.realizationIncl (C.dartPathTop d s),
            C.realizationIncl.continuous.comp (C.dartPathTop d).continuous⟩
        have hqt : γd t = q e := by
          change C.realizationIncl (C.dartPathTop (C.geomEdgeRep geomE) t) = q e
          rw [C.dartPathTop_geomEdgeRep, hqe]
        obtain ⟨liftI, ⟨hlift_t, hlift_comp⟩, -⟩ :=
          hq.existsUnique_continuousMap_lifts_of_convex (convex_Icc (0 : ℝ) 1) γd t e hqt.symm
        have hq0 : q (liftI 0) = C.realizationVert (C.graph.src d) := by
          change (q ∘ liftI) 0 = _
          rw [hlift_comp]
          change C.realizationIncl (C.dartPathTop d 0) = _
          rw [(C.dartPathTop d).source]
        obtain ⟨⟨v', hv'⟩, hΦv⟩ := (hΦV_bij (C.graph.src d)).2 ⟨liftI 0, hq0⟩
        let d' := (p.liftDart v' d hv').val
        have hsrc' : C'.graph.src d' = v' := (p.liftDart v' d hv').property.1
        have hmap' : p.mapE d' = d := (p.liftDart v' d hv').property.2
        have hlift_eq : (ΦE d' : I → E) = liftI := by
          refine hq.eq_of_comp_eq (ΦE d').continuous liftI.continuous ?_ 0 ?_
          · funext s
            let γd' : C(I, C.Realization) :=
              ⟨fun r ↦ C.realizationIncl (C.dartPathTop (p.mapE d') r),
                C.realizationIncl.continuous.comp (C.dartPathTop _).continuous⟩
            have h0d' : γd' 0 = q (ΦV (C'.graph.src d')) := by
              change C.realizationIncl (C.dartPathTop (p.mapE d') 0) = _
              rw [(C.dartPathTop (p.mapE d')).source, hqΦV, p.mapE_src]
            change (q ∘ hq.liftPath γd' (ΦV (C'.graph.src d')) h0d') s = (q ∘ liftI) s
            rw [hq.liftPath_lifts γd' (ΦV (C'.graph.src d')) h0d', hlift_comp]
            change C.realizationIncl (C.dartPathTop (p.mapE d') s) =
              C.realizationIncl (C.dartPathTop d s)
            rw [hmap']
          · rw [(ΦE d').source, hsrc']
            exact congrArg Subtype.val hΦv
        refine ⟨C'.realizationIncl (C'.dartPathTop d' t), ?_⟩
        rw [hΦ_dart d' t, congrFun hlift_eq t, hlift_t]
      · let baseMap : C(Metric.closedBall (0 : ℂ) 1, C.Realization) :=
          (C.realizationFace f).comp
            ⟨diskTwoHomeomorphComplexClosedBall.symm,
              diskTwoHomeomorphComplexClosedBall.symm.continuous⟩
        let w₀ : Metric.closedBall (0 : ℂ) 1 := diskTwoHomeomorphComplexClosedBall z
        have hw₀ : baseMap w₀ = q e := by
          change C.realizationFace f (diskTwoHomeomorphComplexClosedBall.symm
            (diskTwoHomeomorphComplexClosedBall z)) = q e
          rw [Homeomorph.symm_apply_apply, hqe]
        obtain ⟨liftB, ⟨hliftB_w, hliftB_comp⟩, -⟩ :=
          hq.existsUnique_continuousMap_lifts_of_convex (convex_closedBall (0 : ℂ) 1)
            baseMap w₀ e hw₀.symm
        let wbd : Metric.closedBall (0 : ℂ) 1 := diskTwoHomeomorphComplexClosedBall z₀D
        have hqbd : q (liftB wbd) = C.realizationVert (C.faceBase f) := by
          change (q ∘ liftB) wbd = _
          rw [hliftB_comp]
          change C.realizationFace f (diskTwoHomeomorphComplexClosedBall.symm
            (diskTwoHomeomorphComplexClosedBall z₀D)) = _
          rw [Homeomorph.symm_apply_apply, realizationFace_base]
        obtain ⟨⟨v', hv'⟩, hΦv⟩ := (hΦV_bij (C.faceBase f)).2 ⟨liftB wbd, hqbd⟩
        obtain ⟨f', ⟨hf', hbf'⟩, -⟩ := p.face_lift_existsUnique f v' hv'
        have hF_eq : (F' f' : TopCat.disk.{0} 2 → E) =
            fun x ↦ liftB (diskTwoHomeomorphComplexClosedBall x) := by
          refine hq.eq_of_comp_eq (F' f').hom.continuous
            (liftB.continuous.comp diskTwoHomeomorphComplexClosedBall.continuous) ?_ z₀D ?_
          · funext x
            change q (F' f' x) = (q ∘ liftB) (diskTwoHomeomorphComplexClosedBall x)
            rw [hF'_proj f' x, hf', hliftB_comp]
            change _ = C.realizationFace f (diskTwoHomeomorphComplexClosedBall.symm
              (diskTwoHomeomorphComplexClosedBall x))
            rw [Homeomorph.symm_apply_apply]
          · rw [hF'_base f', hbf']
            exact congrArg Subtype.val hΦv
        refine ⟨C'.realizationFace f' z, ?_⟩
        rw [hΦ_face f' z, congrFun hF_eq z]
        exact hliftB_w
  -- Step 4: Prove `Φ` is a closed map (`IsClosedMap Φ`) using `TauCeti.cwComplexPreimage`.
  let Φ_equiv := Equiv.ofBijective Φ hΦ_bij
  have hΦ_closed : IsClosedMap Φ := by
    intro S hS
    let _ : Topology.CWComplex (q ⁻¹' (univ : Set C.Realization)) :=
      TauCeti.cwComplexPreimage (univ : Set C.Realization) hq
    refine (Topology.CWComplex.closed
      (q ⁻¹' (univ : Set C.Realization)) (Φ '' S) (by simp)).mpr fun n c ↦ ?_
    let ce := TauCeti.cellPreimageEquiv (univ : Set C.Realization) hq n c
    have hc_eq : c = (TauCeti.cellPreimageEquiv (univ : Set C.Realization) hq n).symm ce :=
      (Equiv.symm_apply_apply _ c).symm
    let i : Topology.RelCWComplex.cell (univ : Set C.Realization) n := ce.1
    let g_c : C(Metric.closedBall (0 : Fin n → ℝ) 1, E) :=
      ⟨fun x ↦ Topology.RelCWComplex.map (C := q ⁻¹' (univ : Set C.Realization)) n c x.val,
        (Topology.RelCWComplex.continuousOn n c).comp_continuous
          continuous_subtypeVal (fun x ↦ x.property)⟩
    have hqg (x : Metric.closedBall (0 : Fin n → ℝ) 1) :
        q (g_c x) = Topology.RelCWComplex.map (C := (univ : Set C.Realization)) n i x.val := by
      change q (Topology.RelCWComplex.map (C := q ⁻¹' (univ : Set C.Realization)) n c x.val) = _
      rw [hc_eq]
      exact TauCeti.apply_map_cellPreimageEquiv_symm (univ : Set C.Realization) hq ce x.property
    have hpreconnCB : PreconnectedSpace (Metric.closedBall (0 : Fin n → ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp
        (convex_closedBall (0 : Fin n → ℝ) 1).isPreconnected
    have hlift_cell : ∃ g'_c : C(Metric.closedBall (0 : Fin n → ℝ) 1, C'.Realization),
        ∀ x, Φ (g'_c x) = g_c x := by
      let zeroCB : Metric.closedBall (0 : Fin n → ℝ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
      let x' : C'.Realization := Φ_equiv.symm (g_c zeroCB)
      have hx'_eq : Φ x' = g_c zeroCB := Φ_equiv.apply_symm_apply _
      have hp_x' : p.toRealization x' =
          Topology.RelCWComplex.map (C := (univ : Set C.Realization)) n i (zeroCB : Fin n → ℝ) := by
        have h1 := congrFun (congrArg DFunLike.coe hqΦ) x'
        exact h1.symm.trans ((congrArg q hx'_eq).trans (hqg zeroCB))
      rcases n with _ | _ | _ | k
      · refine ⟨ContinuousMap.const _ x', fun x ↦ ?_⟩
        rw [ContinuousMap.const_apply, hx'_eq]
        exact congrArg g_c (Subsingleton.elim zeroCB x)
      · let geomE := C.cellOneEquivRealization i
        let z₀ := (TauCeti.diskHomeomorphClosedBall.{0} 1).symm zeroCB
        let t₀ := diskOneHomeomorphI z₀
        have hz₀ : z₀ ∉ Set.range (TopCat.diskBoundaryInclusion.{0} 1) := by
          have hb : (TauCeti.diskHomeomorphClosedBall.{0} 1 z₀ : Fin 1 → ℝ) ∈
              Metric.ball 0 1 := by
            rw [Homeomorph.apply_symm_apply]
            exact Metric.mem_ball_self zero_lt_one
          exact (TauCeti.diskHomeomorphClosedBall_mem_ball_iff z₀).mp hb
        have ht₀0 : t₀ ≠ 0 := fun ht ↦ hz₀ ⟨diskBoundaryOneHomeomorphBool.symm false,
          diskOneHomeomorphI.injective (by simp [t₀, ht])⟩
        have ht₀1 : t₀ ≠ 1 := fun ht ↦ hz₀ ⟨diskBoundaryOneHomeomorphBool.symm true,
          diskOneHomeomorphI.injective (by simp [t₀, ht])⟩
        rw [C.map_cellOne_realization i zeroCB] at hp_x'
        have hce : C.oneSkeletonEdge geomE t₀ =
            C.oneSkeletonEdge (C.cellOneEquivRealization i)
              (diskOneHomeomorphI ((TauCeti.diskHomeomorphClosedBall.{0} 1).symm zeroCB)) :=
          rfl
        rw [← hce] at hp_x'
        rcases realization_trichotomy C' x' with
            ⟨v', hv'⟩ | ⟨e', t', ht'0, ht'1, he'⟩ | ⟨f', z', hz', hf'⟩
        · rw [hv', p.toRealization_vert] at hp_x'
          exact absurd (C.isClosedEmbedding_realizationIncl.injective hp_x').symm
            (C.oneSkeletonEdge_ne_vert ht₀0 ht₀1 (p.mapV v'))
        · rw [he'] at hp_x' hx'_eq
          have h1s : p.toOneSkeleton (C'.oneSkeletonEdge e' t') =
              C.oneSkeletonEdge geomE t₀ := by
            apply C.isClosedEmbedding_realizationIncl.injective
            change (p.toRealization.comp C'.realizationIncl) _ = _ at hp_x'
            simpa [p.toRealization_comp_incl] using hp_x'
          obtain ⟨d', s', hs'0, hs'1, hEq', hrep', hC'⟩ :=
            dart_orient_rep p (C'.geomEdgeRep e') ht'0 ht'1
          have h1s' : p.toOneSkeleton (C'.dartPathTop (C'.geomEdgeRep e') t') =
              C.oneSkeletonEdge geomE t₀ := by
            rwa [C'.dartPathTop_geomEdgeRep]
          rw [p.toOneSkeleton_dartPathTop, hC'] at h1s'
          obtain ⟨he_eq, hs_eq⟩ := C.oneSkeletonEdge_eq_of_interior hs'0 hs'1 ht₀0 ht₀1 h1s'
          subst hs_eq
          have hmap_d' : p.mapE d' = C.geomEdgeRep geomE := by rw [hrep', he_eq]
          let g'_c : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, C'.Realization) :=
            ⟨fun x ↦ C'.realizationIncl (C'.dartPathTop d'
              (diskOneHomeomorphI ((TauCeti.diskHomeomorphClosedBall.{0} 1).symm x))),
              C'.realizationIncl.continuous.comp ((C'.dartPathTop d').continuous.comp
                (diskOneHomeomorphI.continuous.comp
                  (TauCeti.diskHomeomorphClosedBall.{0} 1).symm.continuous))⟩
          refine ⟨g'_c, ?_⟩
          have _ : PreconnectedSpace (Metric.closedBall (0 : Fin 1 → ℝ) 1) :=
            isPreconnected_iff_preconnectedSpace.mp
              (convex_closedBall (0 : Fin 1 → ℝ) 1).isPreconnected
          have hcomp : Φ ∘ g'_c = g_c := by
            refine hq.eq_of_comp_eq (Φ.continuous.comp g'_c.continuous) g_c.continuous ?_ zeroCB ?_
            · funext x; dsimp only [Function.comp_apply]
              have hq1 : q (Φ (g'_c x)) = p.toRealization (g'_c x) :=
                congrFun (congrArg DFunLike.coe hqΦ) (g'_c x)
              rw [hq1, hqg, C.map_cellOne_realization i x]
              change (p.toRealization.comp C'.realizationIncl) (C'.dartPathTop d' _) = _
              rw [p.toRealization_comp_incl, ContinuousMap.comp_apply,
                p.toOneSkeleton_dartPathTop, hmap_d', C.dartPathTop_geomEdgeRep]
            · change Φ (C'.realizationIncl (C'.dartPathTop d' t₀)) = g_c zeroCB
              rw [hEq', C'.dartPathTop_geomEdgeRep]; exact hx'_eq
          exact congrFun hcomp
        · rw [hf', p.toRealization_face] at hp_x'
          exact absurd hp_x' (C.realizationFace_ne_incl hz' _)
      · let f := C.cellTwoEquivRealization i
        let z₀ := (TauCeti.diskHomeomorphClosedBall.{0} 2).symm zeroCB
        have hz₀ : z₀ ∉ Set.range (TopCat.diskBoundaryInclusion.{0} 2) := by
          have hb : (TauCeti.diskHomeomorphClosedBall.{0} 2 z₀ : Fin 2 → ℝ) ∈
              Metric.ball 0 1 := by
            rw [Homeomorph.apply_symm_apply]; exact Metric.mem_ball_self zero_lt_one
          exact (TauCeti.diskHomeomorphClosedBall_mem_ball_iff z₀).mp hb
        rw [C.map_cellTwo_realization i zeroCB] at hp_x'
        rcases realization_trichotomy C' x' with
            ⟨v', hv'⟩ | ⟨e', t', _, _, he'⟩ | ⟨f', z', hz', hf'⟩
        · rw [hv', p.toRealization_vert] at hp_x'
          exact absurd hp_x'.symm (C.realizationFace_ne_incl hz₀ _)
        · rw [he'] at hp_x'
          change (p.toRealization.comp C'.realizationIncl) _ = _ at hp_x'
          rw [p.toRealization_comp_incl] at hp_x'
          exact absurd hp_x'.symm (C.realizationFace_ne_incl hz₀ _)
        · rw [hf', p.toRealization_face] at hp_x'
          rw [hf'] at hx'_eq
          obtain ⟨hf_eq, hz_eq⟩ := C.realizationFace_eq_of_interior hz' hz₀ hp_x'
          subst hz_eq
          let g'_c : C(Metric.closedBall (0 : Fin 2 → ℝ) 1, C'.Realization) :=
            ⟨fun x ↦ C'.realizationFace f' ((TauCeti.diskHomeomorphClosedBall.{0} 2).symm x),
              (C'.realizationFace f').continuous.comp
                (TauCeti.diskHomeomorphClosedBall.{0} 2).symm.continuous⟩
          refine ⟨g'_c, ?_⟩
          have _ : PreconnectedSpace (Metric.closedBall (0 : Fin 2 → ℝ) 1) :=
            isPreconnected_iff_preconnectedSpace.mp
              (convex_closedBall (0 : Fin 2 → ℝ) 1).isPreconnected
          have hcomp : Φ ∘ g'_c = g_c := by
            refine hq.eq_of_comp_eq (Φ.continuous.comp g'_c.continuous) g_c.continuous ?_ zeroCB ?_
            · funext x; dsimp only [Function.comp_apply]
              have hq1 : q (Φ (g'_c x)) = p.toRealization (g'_c x) :=
                congrFun (congrArg DFunLike.coe hqΦ) (g'_c x)
              rw [hq1, hqg, C.map_cellTwo_realization i x]
              change p.toRealization (C'.realizationFace f' _) = _
              rw [p.toRealization_face, hf_eq]
            · change Φ (C'.realizationFace f' z₀) = g_c zeroCB; exact hx'_eq
          exact congrFun hcomp
      · exact (C.isEmpty_cell_realization (m := k + 3) (by omega)).elim i
    obtain ⟨g'_c, hg'⟩ := hlift_cell
    have hset : (Φ '' S) ∩ Topology.RelCWComplex.closedCell
        (C := q ⁻¹' (univ : Set C.Realization)) n c = g_c '' (g'_c ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨⟨x, hxS, rfl⟩, ⟨u, hu, hyu⟩⟩
        have hgu : g_c ⟨u, hu⟩ = Φ (g'_c ⟨u, hu⟩) := (hg' ⟨u, hu⟩).symm
        change Topology.RelCWComplex.map (C := q ⁻¹' (univ : Set C.Realization)) n c u =
          Φ x at hyu
        have hxu : g'_c ⟨u, hu⟩ = x := hΦ_bij.1 (hgu.symm.trans (hyu.trans rfl))
        exact ⟨⟨u, hu⟩, by simpa [Set.mem_preimage, hxu] using hxS, hyu⟩
      · rintro ⟨u, huS, rfl⟩
        exact ⟨⟨g'_c u, huS, hg' u⟩, ⟨u.val, u.property, rfl⟩⟩
    rw [hset]
    have hcomp_s : IsCompact (g'_c ⁻¹' S) := (hS.preimage g'_c.continuous).isCompact
    exact (hcomp_s.image g_c.continuous).isClosed
  let e : C'.Realization ≃ₜ E :=
    Φ_equiv.toHomeomorphOfContinuousClosed Φ.continuous hΦ_closed
  have hcomp : p.toRealization = q ∘ e :=
    funext fun x ↦ (congrFun (congrArg DFunLike.coe hqΦ) x).symm
  rw [hcomp]
  exact (IsCoveringMap.comp_homeomorph_iff e).mpr hq

/-- Any point in `C'.Realization` mapping to a vertex `C.realizationVert v` under
`p.toRealization` is itself a vertex `C'.realizationVert v'` with `p.mapV v' = v`. -/
theorem exists_vert_of_toRealization_eq {x' : C'.Realization} {v : C.graph.V}
    (hx : p.toRealization x' = C.realizationVert v) :
    ∃ v' : C'.graph.V, p.mapV v' = v ∧ x' = C'.realizationVert v' := by
  rcases realization_trichotomy C' x' with
      ⟨v', hv'⟩ | ⟨e', t', ht'0, ht'1, he'⟩ | ⟨f', z', hz', hf'⟩
  · refine ⟨v', C.realizationVert_injective ?_, hv'⟩
    rw [← p.toRealization_vert, ← hv']
    exact hx
  · exfalso
    rw [he', ← C'.dartPathTop_geomEdgeRep e' t'] at hx
    change (p.toRealization.comp C'.realizationIncl) _ = _ at hx
    rw [p.toRealization_comp_incl] at hx
    simp only [ContinuousMap.comp_apply, p.toOneSkeleton_dartPathTop] at hx
    exact dartPathTop_ne_vert_of_interior C _ ht'0 ht'1 v
      (C.isClosedEmbedding_realizationIncl.injective hx)
  · exfalso
    rw [hf', p.toRealization_face] at hx
    exact C.realizationFace_ne_incl hz' _ hx

/-- When `C` is path-connected and `C'` is nonempty, `p.mapV` is surjective. -/
theorem mapV_surjective (hC : C.IsPathConnected) [Nonempty C'.graph.V] :
    Function.Surjective p.mapV := fun v ↦ by
  obtain ⟨v'⟩ := ‹Nonempty C'.graph.V›
  obtain ⟨γ⟩ := hC.2 (p.mapV v') v
  exact ⟨(p.liftPath γ v' rfl).1, (p.liftPath γ v' rfl).2.2.down⟩

/-- When `C` is path-connected and `C'` is nonempty, `p.mapE` is surjective. -/
theorem mapE_surjective (hC : C.IsPathConnected) [Nonempty C'.graph.V] :
    Function.Surjective p.mapE := fun d ↦ by
  obtain ⟨v', hv'⟩ := p.mapV_surjective hC (C.graph.src d)
  exact ⟨(p.liftDart v' d hv').val, (p.liftDart v' d hv').property.2⟩

/-- When `C` is path-connected and `C'` is nonempty, `p.mapF` is surjective. -/
theorem mapF_surjective (hC : C.IsPathConnected) [Nonempty C'.graph.V] :
    Function.Surjective p.mapF := fun f ↦ by
  obtain ⟨v', hv'⟩ := p.mapV_surjective hC (C.faceBase f)
  obtain ⟨f', ⟨hf', _⟩, -⟩ := p.face_lift_existsUnique f v' hv'
  exact ⟨f', hf'⟩

private lemma darts_facePrefix_eq (C : PolygonalComplex.{0, 0, 0}) (f : C.Face) :
    ∀ (k : ℕ) (hk : k ≤ C.sides f),
      SerreGraph.Path.darts C.graph (C.facePrefix f k hk) =
        List.ofFn (fun i : Fin k ↦ C.side f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
  | 0, _ => by rw [C.facePrefix_zero, SerreGraph.Path.darts_nil]; rfl
  | k + 1, hk => by
      rw [C.facePrefix_succ, SerreGraph.Path.darts_cons,
        darts_facePrefix_eq C f k (Nat.le_of_succ_le hk), List.ofFn_succ', List.concat_eq_append]
      rfl

private lemma liftPath_facePrefix_fst (f' : C'.Face) (k : ℕ)
    (hk : k ≤ C.sides (p.mapF f')) :
    (p.liftPath ((C.facePrefix (p.mapF f') k hk).cast (C.faceVertex_zero _) rfl)
      (C'.faceBase f') (p.mapV_faceBase f')).1 = C'.faceVertex f' k := by
  have hk' : k ≤ C'.sides f' := (p.sides_mapF f').symm ▸ hk
  have hdarts : (SerreGraph.Path.darts C'.graph
      ((C'.facePrefix f' k hk').cast (C'.faceVertex_zero f') rfl)).map p.mapE =
      SerreGraph.Path.darts C.graph
        ((C.facePrefix (p.mapF f') k hk).cast (C.faceVertex_zero _) rfl) := by
    rw [SerreGraph.Path.darts_cast, SerreGraph.Path.darts_cast,
      darts_facePrefix_eq, darts_facePrefix_eq, List.map_ofFn]
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    simp only [List.getElem_ofFn, Function.comp_apply]
    exact p.side_mapF f' ⟨j, Nat.lt_of_lt_of_le (by simpa using hj₂) hk'⟩
  have h := p.liftPath_unique
    (p.liftPath ((C.facePrefix (p.mapF f') k hk).cast (C.faceVertex_zero _) rfl)
      (C'.faceBase f') (p.mapV_faceBase f')).2.1
    ((C'.facePrefix f' k hk').cast (C'.faceVertex_zero f') rfl)
    ((p.liftPath_darts_map _ _ _).trans hdarts.symm)
  exact congrArg Sigma.fst h

private lemma liftPath_facePrefix_reverse_fst (f' : C'.Face) (k : ℕ)
    (hk : k ≤ C.sides (p.mapF f')) :
    (p.liftPath ((C.facePrefix (p.mapF f') k hk).cast (C.faceVertex_zero _) rfl).reverse
      (C'.faceVertex f' k) (by
        rw [← p.liftPath_facePrefix_fst f' k hk]
        exact (p.liftPath _ _ _).2.2.down)).1 = C'.faceBase f' := by
  set γ := (C.facePrefix (p.mapF f') k hk).cast (C.faceVertex_zero _) rfl
  have h1 : (p.liftPath γ (C'.faceBase f') (p.mapV_faceBase f')).1 = C'.faceVertex f' k :=
    p.liftPath_facePrefix_fst f' k hk
  have h0 : p.mapV (C'.faceVertex f' k) = C.faceVertex (p.mapF f') k := by
    rw [← h1]
    exact (p.liftPath γ (C'.faceBase f') (p.mapV_faceBase f')).2.2.down
  have hc : (p.liftPath γ.reverse (C'.faceVertex f' k) h0).1 =
      (p.liftPath γ.reverse (p.liftPath γ (C'.faceBase f') (p.mapV_faceBase f')).1
        (p.liftPath γ (C'.faceBase f') (p.mapV_faceBase f')).2.2.down).1 :=
    p.liftPath_end_congr γ.reverse h1.symm h0 _
  refine hc.trans ?_
  have hcomp := p.liftPath_comp_fst γ γ.reverse (C'.faceBase f') (p.mapV_faceBase f')
  exact hcomp.symm.trans ((p.liftPath_end_eq_of_pathHomotopic
    (PathHomotopic.comp_reverse_self γ) (C'.faceBase f') (p.mapV_faceBase f')).trans rfl)

/-- Induced bijection on corners sharing a given outgoing dart `d' : C'.graph.E`. -/
def dartCornerEquiv (d' : C'.graph.E) :
    {c' : C'.Corner // C'.outgoing c' = d'} ≃
      {c : C.Corner // C.outgoing c = p.mapE d'} :=
  Equiv.ofBijective
    (fun c' ↦
      ⟨⟨p.mapF c'.val.1, ⟨c'.val.2.val, (p.sides_mapF c'.val.1).symm ▸ c'.val.2.isLt⟩⟩, by
        rw [PolygonalComplex.outgoing_def]; dsimp only
        rw [← p.side_mapF, ← PolygonalComplex.outgoing_def, c'.property]⟩)
    (by
      constructor
      · rintro ⟨⟨f₁', k₁'⟩, hc₁⟩ ⟨⟨f₂', k₂'⟩, hc₂⟩ hEq
        have hEq' : (⟨p.mapF f₁', k₁'.cast (p.sides_mapF f₁').symm⟩ : C.Corner) =
            ⟨p.mapF f₂', k₂'.cast (p.sides_mapF f₂').symm⟩ := congrArg Subtype.val hEq
        have hf_eq : p.mapF f₁' = p.mapF f₂' := congrArg Sigma.fst hEq'
        have hk_val : k₁'.val = k₂'.val := congrArg (fun c : C.Corner ↦ c.2.val) hEq'
        have hk₁ : k₁'.val ≤ C.sides (p.mapF f₁') := by rw [p.sides_mapF]; exact k₁'.isLt.le
        have hk₂ : k₂'.val ≤ C.sides (p.mapF f₂') := by rw [p.sides_mapF]; exact k₂'.isLt.le
        have hv₁ : C'.faceVertex f₁' k₁'.val = C'.graph.src d' := by
          rw [C'.faceVertex_of_lt f₁' k₁'.isLt, ← hc₁, PolygonalComplex.outgoing_def]
        have hv₂ : C'.faceVertex f₂' k₂'.val = C'.graph.src d' := by
          rw [C'.faceVertex_of_lt f₂' k₂'.isLt, ← hc₂, PolygonalComplex.outgoing_def]
        have hb₁ := p.liftPath_facePrefix_reverse_fst f₁' k₁'.val hk₁
        have hb₂ := p.liftPath_facePrefix_reverse_fst f₂' k₂'.val hk₂
        have hcast_rev : ∀ {f₀ : C.Face} {m : ℕ} (hm : m ≤ C.sides f₀)
            (f₁ : C.Face) (hf : f₀ = f₁) (m₁ : ℕ) (hm₁ : m₁ ≤ C.sides f₁) (hmm : m = m₁)
            (x₁' x₂' : C'.graph.V) (hx : x₁' = x₂') (h1 h2),
            (p.liftPath ((C.facePrefix f₀ m hm).cast (C.faceVertex_zero _) rfl).reverse
              x₁' h1).1 =
            (p.liftPath ((C.facePrefix f₁ m₁ hm₁).cast (C.faceVertex_zero _) rfl).reverse
              x₂' h2).1 := by
          rintro f₀ m hm _ rfl _ hm₁ rfl x₁' _ rfl h1 h2; rfl
        have hbase_eq : C'.faceBase f₁' = C'.faceBase f₂' :=
          hb₁.symm.trans ((hcast_rev hk₁ (p.mapF f₂') hf_eq k₂'.val hk₂ hk_val
            (C'.faceVertex f₁' k₁'.val) (C'.faceVertex f₂' k₂'.val)
            (hv₁.trans hv₂.symm) _ _).trans hb₂)
        obtain ⟨f', -, hf'_uniq⟩ :=
          p.face_lift_existsUnique (p.mapF f₂') (C'.faceBase f₂') (p.mapV_faceBase f₂')
        have hf'_eq : f₁' = f₂' :=
          (hf'_uniq f₁' ⟨hf_eq, hbase_eq⟩).trans (hf'_uniq f₂' ⟨rfl, rfl⟩).symm
        subst hf'_eq; exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hk_val)))
      · rintro ⟨⟨f, k⟩, hkc⟩
        have hk_le : k.val ≤ C.sides f := k.isLt.le
        let γ := (C.facePrefix f k.val hk_le).cast (C.faceVertex_zero f) rfl
        have hsrc_v : p.mapV (C'.graph.src d') = C.faceVertex f k.val := by
          rw [← p.mapE_src, ← hkc, PolygonalComplex.outgoing_def, C.faceVertex_of_lt f k.isLt]
        let v₀' := (p.liftPath γ.reverse (C'.graph.src d') hsrc_v).1
        have hv₀' : p.mapV v₀' = C.faceBase f :=
          (p.liftPath γ.reverse (C'.graph.src d') hsrc_v).2.2.down
        obtain ⟨f', ⟨hf', hbf'⟩, -⟩ := p.face_lift_existsUnique f v₀' hv₀'
        subst hf'
        have hv_eq : C'.faceVertex f' k.val = C'.graph.src d' := by
          have h1 : (p.liftPath γ v₀' hv₀').1 = C'.faceVertex f' k.val :=
            (p.liftPath_end_congr γ hbf'.symm hv₀' (p.mapV_faceBase f')).trans
              (p.liftPath_facePrefix_fst f' k.val hk_le)
          have hcomp := p.liftPath_comp_fst γ.reverse γ (C'.graph.src d') hsrc_v
          have h2 : (p.liftPath γ v₀' hv₀').1 = C'.graph.src d' :=
            hcomp.symm.trans ((p.liftPath_end_eq_of_pathHomotopic
              (PathHomotopic.reverse_comp_self γ) (C'.graph.src d') hsrc_v).trans rfl)
          exact h1.symm.trans h2
        let k' : Fin (C'.sides f') := k.cast (p.sides_mapF f')
        have hd_out : C'.outgoing ⟨f', k'⟩ = d' := by
          apply p.liftDart_unique (v' := C'.graph.src d')
          · rw [C'.outgoing_def]; dsimp only; rw [← C'.faceVertex_of_lt f' k'.isLt]; exact hv_eq
          · rfl
          · rw [PolygonalComplex.outgoing_def]; dsimp only; rw [p.side_mapF]
            exact (PolygonalComplex.outgoing_def C ⟨p.mapF f', k⟩).symm.trans hkc
        exact ⟨⟨⟨f', k'⟩, hd_out⟩, Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))⟩)

/-- Combinatorial covering maps preserve `sideCount` on darts. -/
theorem sideCount_mapE (d' : C'.graph.E) :
    C'.sideCount d' = C.sideCount (p.mapE d') := by
  rw [PolygonalComplex.sideCount_def, PolygonalComplex.sideCount_def]
  exact Nat.card_congr (p.dartCornerEquiv d')

/-- Induced star bijection at every vertex `v' : C'.graph.V`. -/
def starEquiv (v' : C'.graph.V) :
    {d' : C'.graph.E // C'.graph.src d' = v'} ≃
      {d : C.graph.E // C.graph.src d = p.mapV v'} :=
  Equiv.ofBijective _ (p.star_bijective v')

/-- Constructing corner bijectivity at every vertex from `star_bijective` and
per-dart corner bijectivity. -/
theorem cornerBijective_of_dartCornerBijective {C₁ C₂ : PolygonalComplex.{0, 0, 0}}
    (mapV : C₁.graph.V → C₂.graph.V) (mapE : C₁.graph.E → C₂.graph.E)
    (mapF : C₁.Face → C₂.Face)
    (map_src : ∀ d, C₂.graph.src (mapE d) = mapV (C₁.graph.src d))
    (map_sides : ∀ f, C₂.sides (mapF f) = C₁.sides f)
    (map_side : ∀ (f : C₁.Face) (k : Fin (C₁.sides f)),
      mapE (C₁.side f k) = C₂.side (mapF f) ⟨k.val, (map_sides f).symm ▸ k.isLt⟩)
    (hstar : ∀ v : C₁.graph.V,
      Function.Bijective (fun d : {d : C₁.graph.E // C₁.graph.src d = v} ↦
        (⟨mapE d.val, (map_src d.val).trans (congrArg mapV d.property)⟩ :
          {e : C₂.graph.E // C₂.graph.src e = mapV v})))
    (hdart : ∀ d : C₁.graph.E,
      Function.Bijective (fun c : {c : C₁.Corner // C₁.outgoing c = d} ↦
        (⟨⟨mapF c.val.1, ⟨c.val.2.val, (map_sides c.val.1).symm ▸ c.val.2.isLt⟩⟩, by
          rw [PolygonalComplex.outgoing_def]; dsimp only
          rw [← map_side, ← PolygonalComplex.outgoing_def, c.property]⟩ :
          {c' : C₂.Corner // C₂.outgoing c' = mapE d}))) :
    ∀ v : C₁.graph.V,
      Function.Bijective (fun c : {c : C₁.Corner // C₁.cornerVertex c = v} ↦
        (⟨⟨mapF c.val.1, ⟨c.val.2.val, (map_sides c.val.1).symm ▸ c.val.2.isLt⟩⟩, by
          rw [← C₂.src_outgoing, PolygonalComplex.outgoing_def]; dsimp only
          rw [← map_side, map_src, ← PolygonalComplex.outgoing_def, C₁.src_outgoing]
          exact congrArg mapV c.property⟩ :
          {c' : C₂.Corner // C₂.cornerVertex c' = mapV v})) := by
  intro v; constructor
  · rintro ⟨c₁, hv₁⟩ ⟨c₂, hv₂⟩ hEq
    have hEq' : (⟨mapF c₁.1, ⟨c₁.2.val, (map_sides c₁.1).symm ▸ c₁.2.isLt⟩⟩ : C₂.Corner) =
        ⟨mapF c₂.1, ⟨c₂.2.val, (map_sides c₂.1).symm ▸ c₂.2.isLt⟩⟩ := congrArg Subtype.val hEq
    have hc1 : mapE (C₁.outgoing c₁) =
        C₂.outgoing ⟨mapF c₁.1, ⟨c₁.2.val, (map_sides c₁.1).symm ▸ c₁.2.isLt⟩⟩ := by
      rw [PolygonalComplex.outgoing_def, PolygonalComplex.outgoing_def]; exact map_side c₁.1 c₁.2
    have hc2 : mapE (C₁.outgoing c₂) =
        C₂.outgoing ⟨mapF c₂.1, ⟨c₂.2.val, (map_sides c₂.1).symm ▸ c₂.2.isLt⟩⟩ := by
      rw [PolygonalComplex.outgoing_def, PolygonalComplex.outgoing_def]; exact map_side c₂.1 c₂.2
    have hout : mapE (C₁.outgoing c₁) = mapE (C₁.outgoing c₂) := by rw [hc1, hc2, hEq']
    have hd : C₁.outgoing c₁ = C₁.outgoing c₂ := congrArg Subtype.val
      ((hstar v).1 (a₁ := ⟨C₁.outgoing c₁, (C₁.src_outgoing c₁).trans hv₁⟩)
        (a₂ := ⟨C₁.outgoing c₂, (C₁.src_outgoing c₂).trans hv₂⟩) (Subtype.ext hout))
    have hc := (hdart (C₁.outgoing c₁)).1
      (a₁ := ⟨c₁, rfl⟩) (a₂ := ⟨c₂, hd.symm⟩) (Subtype.ext hEq')
    have hc_val : c₁ = c₂ := congrArg Subtype.val hc
    exact Subtype.ext hc_val
  · rintro ⟨c', hv'⟩
    obtain ⟨⟨d, hds⟩, hde⟩ := (hstar v).2 ⟨C₂.outgoing c', (C₂.src_outgoing c').trans hv'⟩
    obtain ⟨⟨c, hcd⟩, hce⟩ := (hdart d).2 ⟨c', (congrArg Subtype.val hde).symm⟩
    have hce_val : (⟨mapF c.1, ⟨c.2.val, (map_sides c.1).symm ▸ c.2.isLt⟩⟩ : C₂.Corner) = c' :=
      congrArg Subtype.val hce
    exact ⟨⟨c, by rw [← C₁.src_outgoing, hcd, hds]⟩, Subtype.ext hce_val⟩

/-- Local corner bijectivity at every vertex `v' : C'.graph.V` of a `CoveringMap`. -/
theorem corner_bijective (v' : C'.graph.V) :
    Function.Bijective (fun c : {c : C'.Corner // C'.cornerVertex c = v'} ↦
      (⟨⟨p.mapF c.val.1, ⟨c.val.2.val, (p.sides_mapF c.val.1).symm ▸ c.val.2.isLt⟩⟩, by
        rw [← C.src_outgoing, PolygonalComplex.outgoing_def]; dsimp only
        rw [← p.side_mapF, p.mapE_src, ← PolygonalComplex.outgoing_def, C'.src_outgoing]
        exact congrArg p.mapV c.property⟩ :
        {c' : C.Corner // C.cornerVertex c' = p.mapV v'})) :=
  cornerBijective_of_dartCornerBijective p.mapV p.mapE p.mapF p.mapE_src p.sides_mapF
    (fun f k ↦ p.side_mapF f k) p.star_bijective (fun d ↦ (p.dartCornerEquiv d).bijective) v'

/-- Induced corner bijection at a vertex `v' : C'.graph.V`. -/
def cornerEquiv (v' : C'.graph.V) :
    {c : C'.Corner // C'.cornerVertex c = v'} ≃
      {c' : C.Corner // C.cornerVertex c' = p.mapV v'} :=
  Equiv.ofBijective _ (p.corner_bijective v')

/-- Construct a `CoveringMap` from vertex-star and vertex-corner bijections. -/
def ofCornerBijective {C' C : PolygonalComplex.{0, 0, 0}}
    (mapV : C'.graph.V → C.graph.V) (mapE : C'.graph.E → C.graph.E)
    (mapF : C'.Face → C.Face)
    (mapE_src : ∀ d, C.graph.src (mapE d) = mapV (C'.graph.src d))
    (mapE_rev : ∀ d, mapE (C'.graph.rev d) = C.graph.rev (mapE d))
    (sides_mapF : ∀ f', C.sides (mapF f') = C'.sides f')
    (side_mapF : ∀ (f' : C'.Face) (k : Fin (C'.sides f')),
      mapE (C'.side f' k) = C.side (mapF f') ⟨k.val, (sides_mapF f').symm ▸ k.isLt⟩)
    (star_bijective : ∀ v' : C'.graph.V,
      Function.Bijective (fun d' : {d' : C'.graph.E // C'.graph.src d' = v'} ↦
        (⟨mapE d'.val, (mapE_src d'.val).trans (congrArg mapV d'.property)⟩ :
          {d : C.graph.E // C.graph.src d = mapV v'})))
    (corner_bijective : ∀ v' : C'.graph.V,
      Function.Bijective (fun c : {c : C'.Corner // C'.cornerVertex c = v'} ↦
        (⟨⟨mapF c.val.1, ⟨c.val.2.val, (sides_mapF c.val.1).symm ▸ c.val.2.isLt⟩⟩, by
          rw [← C.src_outgoing, PolygonalComplex.outgoing_def]; dsimp only
          rw [← side_mapF, mapE_src, ← PolygonalComplex.outgoing_def, C'.src_outgoing]
          exact congrArg mapV c.property⟩ :
          {c' : C.Corner // C.cornerVertex c' = mapV v'}))) :
    CoveringMap C' C where
  mapV := mapV
  mapE := mapE
  mapF := mapF
  mapE_src := mapE_src
  mapE_rev := mapE_rev
  sides_mapF := sides_mapF
  side_mapF := side_mapF
  star_bijective := star_bijective
  face_lift_existsUnique f v' hv' := by
    let c₀ : C.Corner := ⟨f, ⟨0, C.sides_pos f⟩⟩
    have hc₀ : C.cornerVertex c₀ = mapV v' := by
      rw [← C.src_outgoing, PolygonalComplex.outgoing_def, ← C.faceBase_def]; exact hv'.symm
    obtain ⟨⟨⟨f', k'⟩, hkv'⟩, himg⟩ := (corner_bijective v').2 ⟨c₀, hc₀⟩
    have hSigma : (⟨mapF f', ⟨k'.val, (sides_mapF f').symm ▸ k'.isLt⟩⟩ : C.Corner) = c₀ :=
      congrArg Subtype.val himg
    have hf' : mapF f' = f := congrArg Sigma.fst hSigma
    have hk'_eq : k' = ⟨0, C'.sides_pos f'⟩ :=
      Fin.ext (congrArg (fun c : C.Corner ↦ c.2.val) hSigma)
    have hbf' : C'.faceBase f' = v' := by
      rw [C'.faceBase_def, ← hk'_eq]
      change C'.graph.src (C'.side (⟨f', k'⟩ : C'.Corner).1 (⟨f', k'⟩ : C'.Corner).2) = v'
      rw [← C'.outgoing_def, C'.src_outgoing]; exact hkv'
    refine ⟨f', ⟨hf', hbf'⟩, fun f₁' ⟨hf₁', hbf₁'⟩ ↦ ?_⟩
    let c₁' : {c : C'.Corner // C'.cornerVertex c = v'} := ⟨⟨f₁', ⟨0, C'.sides_pos f₁'⟩⟩, by
      rw [← C'.src_outgoing, PolygonalComplex.outgoing_def]; dsimp only
      rw [← C'.faceBase_def]; exact hbf₁'⟩
    let c₂' : {c : C'.Corner // C'.cornerVertex c = v'} := ⟨⟨f', ⟨0, C'.sides_pos f'⟩⟩, by
      rw [← C'.src_outgoing, PolygonalComplex.outgoing_def]; dsimp only
      rw [← C'.faceBase_def]; exact hbf'⟩
    let F_map : {c : C'.Corner // C'.cornerVertex c = v'} →
        {c' : C.Corner // C.cornerVertex c' = mapV v'} :=
      fun c ↦ ⟨⟨mapF c.val.1, ⟨c.val.2.val, (sides_mapF c.val.1).symm ▸ c.val.2.isLt⟩⟩, by
        rw [← C.src_outgoing, PolygonalComplex.outgoing_def]; dsimp only
        rw [← side_mapF, mapE_src, ← PolygonalComplex.outgoing_def, C'.src_outgoing]
        exact congrArg mapV c.property⟩
    have himg₁₂ : F_map c₁' = F_map c₂' := Subtype.ext (Sigma.ext (hf₁'.trans hf'.symm)
      ((Fin.heq_ext_iff (congrArg C.sides (hf₁'.trans hf'.symm))).mpr rfl))
    exact congrArg (fun c : {c : C'.Corner // C'.cornerVertex c = v'} ↦ c.val.1)
      ((corner_bijective v').1 himg₁₂)

end CoveringMap
end CombinatorialCovering
end TauCeti.PolygonalComplex
