module

public import PaperLib.Combinatorics.PolygonalComplex.Cover
public import PaperLib.Combinatorics.PolygonalComplex.Realization.Covering
public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth
public import TauCeti.Topology.Covering.IsFiniteCover

import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Homotopy.Covering
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Finite Covers of Polygonal Realizations and the Commensurability Obstruction

This module establishes the fundamental-group finite-index theorem for topological finite covers
`TauCeti.IsFiniteCover`, deduces the **topological finite-cover commensurability obstruction**
(`TauCeti.not_exists_common_finiteCover_of_not_commensurable`), and shows that combinatorial
covering maps with finite vertex fibers (in particular positive-degree permutation covers
`C.permCover α hα`) induce topological finite covers on CW realizations.

## Main declarations

- `TauCeti.IsFiniteCover.mapOfEq_injective_and_finiteIndex`: a finite cover `p : E → X` induces
  an injective finite-index homomorphism `π₁(E, e₀) →* π₁(X, x₀)`.
- `TauCeti.isAbstractlyCommensurable_of_common_finiteCover`: any two spaces admitting a common
  nonempty finite cover have abstractly commensurable fundamental groups.
- `TauCeti.not_exists_common_finiteCover_of_not_commensurable`: if `π₁(X₁, x₁)` and `π₁(X₂, x₂)`
  are not abstractly commensurable, then `X₁` and `X₂` admit no common nonempty finite cover.
- `TauCeti.PolygonalComplex.CoveringMap.fiberVertEquiv`,
  `TauCeti.PolygonalComplex.CoveringMap.surjective_toRealization`,
  `TauCeti.PolygonalComplex.CoveringMap.isFiniteCover_toRealization`: finite-fiber combinatorial
  covering maps induce topological `TauCeti.IsFiniteCover` maps on realizations.
- `TauCeti.PolygonalComplex.permCoverCoveringMap`,
  `TauCeti.PolygonalComplex.isFiniteCover_toRealization_permCover`: canonical combinatorial and
  topological finite covers associated to permutation `1`-cocycles `α`.

## References

* Natalia S. Dergacheva, Anton A. Klyachko, *Forester's lattices and small non-Leighton
  complexes*, arXiv:2407.06680 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set

/-! ### 1. Finite-Cover Fundamental-Group Finite-Index Theorem and Commensurability Obstruction -/

section FiniteCoverObstruction

/-- **Finite-Index Fundamental-Group Theorem for Finite Covers**: if `p : E → X` is a finite
cover (`TauCeti.IsFiniteCover p`), then for any `e₀ : E` with `p e₀ = x₀`, the induced homomorphism
`π₁(E, e₀) →* π₁(X, x₀)` is injective and its image has finite index. -/
theorem TauCeti.IsFiniteCover.mapOfEq_injective_and_finiteIndex
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : TauCeti.IsFiniteCover p) (e₀ : E) {x₀ : X} (he₀ : p e₀ = x₀) :
    Function.Injective (FundamentalGroup.mapOfEq ⟨p, hp.isCoveringMap.continuous⟩ he₀) ∧
      (FundamentalGroup.mapOfEq ⟨p, hp.isCoveringMap.continuous⟩ he₀).range.FiniteIndex := by
  refine ⟨hp.isCoveringMap.mapOfEq_injective he₀, ?_⟩
  have : Finite (p ⁻¹' {x₀}) := hp.finite_fiber x₀
  let _ := hp.isCoveringMap.fundamentalGroupMulAction x₀
  let e : p ⁻¹' {x₀} := ⟨e₀, he₀⟩
  have hstab : MulAction.stabilizer (FundamentalGroup X x₀) e =
      (FundamentalGroup.mapOfEq ⟨p, hp.isCoveringMap.continuous⟩ he₀).range :=
    hp.isCoveringMap.stabilizer_eq_range e
  rw [← hstab]
  have hfin_quot : Finite (FundamentalGroup X x₀ ⧸
      MulAction.stabilizer (FundamentalGroup X x₀) e) :=
    Finite.of_injective
      (fun q ↦ ((MulAction.orbitEquivQuotientStabilizer (FundamentalGroup X x₀) e).symm q :
        p ⁻¹' {x₀}))
      (Subtype.coe_injective.comp
        (MulAction.orbitEquivQuotientStabilizer (FundamentalGroup X x₀) e).symm.injective)
  exact ⟨Nat.card_pos.ne'⟩

namespace IsCoveringMap

/-- If two spaces `X₁` and `X₂` admit a common nonempty finite cover `E`, then `π₁(X₁, p₁ e₀)` and
`π₁(X₂, p₂ e₀)` are abstractly commensurable. -/
theorem isAbstractlyCommensurable_of_common_finiteCover
    {E X₁ X₂ : Type*} [TopologicalSpace E] [TopologicalSpace X₁] [TopologicalSpace X₂]
    {p₁ : E → X₁} {p₂ : E → X₂} (hp₁ : TauCeti.IsFiniteCover p₁) (hp₂ : TauCeti.IsFiniteCover p₂)
    (e₀ : E) :
    Group.IsAbstractlyCommensurable
      (FundamentalGroup X₁ (p₁ e₀)) (FundamentalGroup X₂ (p₂ e₀)) := by
  obtain ⟨hinj₁, hfin₁⟩ := hp₁.mapOfEq_injective_and_finiteIndex e₀ rfl
  obtain ⟨hinj₂, hfin₂⟩ := hp₂.mapOfEq_injective_and_finiteIndex e₀ rfl
  let f₁ := FundamentalGroup.mapOfEq ⟨p₁, hp₁.isCoveringMap.continuous⟩ (rfl : p₁ e₀ = p₁ e₀)
  let f₂ := FundamentalGroup.mapOfEq ⟨p₂, hp₂.isCoveringMap.continuous⟩ (rfl : p₂ e₀ = p₂ e₀)
  let e₁ : FundamentalGroup E e₀ ≃* f₁.range := MulEquiv.ofBijective f₁.rangeRestrict
    ⟨fun a b h ↦ hinj₁ (congrArg Subtype.val h), f₁.rangeRestrict_surjective⟩
  let e₂ : FundamentalGroup E e₀ ≃* f₂.range := MulEquiv.ofBijective f₂.rangeRestrict
    ⟨fun a b h ↦ hinj₂ (congrArg Subtype.val h), f₂.rangeRestrict_surjective⟩
  rw [Group.isAbstractlyCommensurable_iff]
  exact ⟨f₁.range, f₂.range, hfin₁, hfin₂, ⟨e₁.symm.trans e₂⟩⟩

/-- **Topological Finite-Cover Commensurability Obstruction**: if two pointed path-connected spaces
`(X₁, x₁)` and `(X₂, x₂)` have non-commensurable fundamental groups
(`¬ Group.IsAbstractlyCommensurable`), then `X₁` and `X₂` admit **no** common nonempty finite cover.
-/
theorem not_exists_common_finiteCover_of_not_commensurable
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [PathConnectedSpace X₁] [PathConnectedSpace X₂] {x₁ : X₁} {x₂ : X₂}
    (hnc : ¬ Group.IsAbstractlyCommensurable
      (FundamentalGroup X₁ x₁) (FundamentalGroup X₂ x₂)) :
    ¬ ∃ (E : Type _) (_ : TopologicalSpace E) (_ : Nonempty E)
        (p₁ : E → X₁) (p₂ : E → X₂),
        TauCeti.IsFiniteCover p₁ ∧ TauCeti.IsFiniteCover p₂ := by
  rintro ⟨E, _, ⟨e₀⟩, p₁, p₂, hp₁, hp₂⟩
  have hcomm := isAbstractlyCommensurable_of_common_finiteCover hp₁ hp₂ e₀
  obtain ⟨γ₁⟩ := PathConnectedSpace.joined (p₁ e₀) x₁
  obtain ⟨γ₂⟩ := PathConnectedSpace.joined (p₂ e₀) x₂
  let iso₁ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ₁
  let iso₂ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ₂
  exact hnc ((Group.IsAbstractlyCommensurable.of_mulEquiv iso₁).symm.trans
    (hcomm.trans (Group.IsAbstractlyCommensurable.of_mulEquiv iso₂)))

end IsCoveringMap

end FiniteCoverObstruction

namespace TauCeti.PolygonalComplex

/-! ### 2. Finite Fibers and Permutation Covers on Polygonal Realizations -/

section PolygonalFiniteCover

namespace CoveringMap

variable {C' C : PolygonalComplex.{0, 0, 0}} (p : CoveringMap C' C)

/-- Combinatorial covering fiber bijection at any base vertex `v`: the realization fiber over
`C.realizationVert v` is in canonical bijection with `{v' : C'.graph.V // p.mapV v' = v}`. -/
def fiberVertEquiv (v : C.graph.V) :
    (p.toRealization ⁻¹' {C.realizationVert v}) ≃ {v' : C'.graph.V // p.mapV v' = v} where
  toFun x :=
    ⟨(p.exists_vert_of_toRealization_eq x.property).choose,
      (p.exists_vert_of_toRealization_eq x.property).choose_spec.1⟩
  invFun v' :=
    ⟨C'.realizationVert v'.val, by
      rw [Set.mem_preimage, Set.mem_singleton_iff, p.toRealization_vert, v'.property]⟩
  left_inv x := Subtype.ext (p.exists_vert_of_toRealization_eq x.property).choose_spec.2.symm
  right_inv v' := by
    apply Subtype.ext
    apply C'.realizationVert_injective
    exact (p.exists_vert_of_toRealization_eq (v := v) (x' := C'.realizationVert v'.val)
      (by rw [p.toRealization_vert, v'.property])).choose_spec.2.symm

/-- For path-connected `C` and nonempty `C'`, `p.toRealization` is surjective. -/
theorem surjective_toRealization (hC : C.IsPathConnected) [Nonempty C'.graph.V] :
    Function.Surjective p.toRealization := by
  have : PathConnectedSpace C.Realization := C.pathConnectedSpace_realization hC
  have : Nonempty C'.Realization := ⟨C'.realizationVert (Classical.arbitrary C'.graph.V)⟩
  exact _root_.IsCoveringMap.surjective (p.isCoveringMap_toRealization hC)

/-- **Combinatorial coverings with finite vertex fibers induce topological finite covers**: if `C`
is path-connected, `C'` has a vertex, and every vertex fiber `{v' // p.mapV v' = v}` is finite,
then `p.toRealization : C'.Realization → C.Realization` is a `TauCeti.IsFiniteCover`. -/
theorem isFiniteCover_toRealization (hC : C.IsPathConnected) [Nonempty C'.graph.V]
    (hfin : ∀ v : C.graph.V, Finite {v' : C'.graph.V // p.mapV v' = v}) :
    TauCeti.IsFiniteCover p.toRealization where
  isCoveringMap := p.isCoveringMap_toRealization hC
  surjective := p.surjective_toRealization hC
  finite_fiber x := by
    obtain ⟨v₀⟩ := hC.1
    have : PathConnectedSpace C.Realization := C.pathConnectedSpace_realization hC
    obtain ⟨ν⟩ := _root_.IsCoveringMap.nonempty_fiber_equiv
      (p.isCoveringMap_toRealization hC) x (C.realizationVert v₀)
    have _ : Finite {v' : C'.graph.V // p.mapV v' = v₀} := hfin v₀
    exact Finite.of_equiv _ ((p.fiberVertEquiv v₀).symm.trans ν.symm)

end CoveringMap

/-- Any permutation covering complex `C.permCover α hα` carries a canonical combinatorial
`CoveringMap (C.permCover α hα) C`. -/
def permCoverCoveringMap (C : PolygonalComplex.{0, 0, 0}) {n : ℕ}
    (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) :
    CoveringMap (C.permCover α hα) C where
  mapV x := (C.permCoverVertEquiv α hα x).1
  mapE d := (C.permCoverDartEquiv α hα d).1
  mapF fi := (C.permCoverFaceEquiv α hα fi).1
  mapE_src _ := rfl
  mapE_rev _ := rfl
  sides_mapF fi := (C.length_rawCoverFaceBoundary α hα fi).symm
  side_mapF fi k := by
    rcases fi with ⟨f₀, i₀⟩
    have hside : ((C.permCover α hα).side (f₀, i₀) k : (C.coverGraph α).E) =
        (SerreGraph.Path.darts (C.coverGraph α)
          (C.rawCoverFaceBoundary α hα (f₀, i₀)))[k.val]'(by
          rw [SerreGraph.Path.length_darts]
          exact k.isLt) := rfl
    have hdarts : (SerreGraph.Path.darts (C.coverGraph α)
        (C.rawCoverFaceBoundary α hα (f₀, i₀))).map (fun d : (C.coverGraph α).E ↦ d.1) =
        List.ofFn (C.side f₀) := by
      have hc : C.rawCoverFaceBoundary α hα (f₀, i₀) =
          (C.rawLiftPath α i₀ (C.faceBoundary f₀)).cast rfl
            (C.rawCoverV_ext α rfl (by
              rw [← coboundary1_def, hα f₀, inv_one, Equiv.Perm.one_apply])) := rfl
      rw [hc, SerreGraph.Path.darts_cast, C.darts_rawLiftPath_fst, C.darts_faceBoundary]
    have hlen : k.val < ((SerreGraph.Path.darts (C.coverGraph α)
        (C.rawCoverFaceBoundary α hα (f₀, i₀))).map
          (fun d : (C.coverGraph α).E ↦ d.1)).length := by
      rw [hdarts, List.length_ofFn]
      exact (C.length_rawCoverFaceBoundary α hα (f₀, i₀)) ▸ k.isLt
    have hget : ((SerreGraph.Path.darts (C.coverGraph α)
        (C.rawCoverFaceBoundary α hα (f₀, i₀)))[k.val]'(by
          rw [SerreGraph.Path.length_darts]
          exact k.isLt)).1 =
        ((SerreGraph.Path.darts (C.coverGraph α)
          (C.rawCoverFaceBoundary α hα (f₀, i₀))).map
            (fun d : (C.coverGraph α).E ↦ d.1))[k.val]'hlen :=
      (List.getElem_map (f := fun d : (C.coverGraph α).E ↦ d.1)).symm
    change ((C.permCover α hα).side (f₀, i₀) k : (C.coverGraph α).E).1 = _
    rw [hside, hget]
    simp only [hdarts, List.getElem_ofFn]
    rfl
  star_bijective v' := by
    rcases v' with ⟨v, i⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e₁, j₁⟩, h₁⟩ ⟨⟨e₂, j₂⟩, h₂⟩ hEq
      have he : e₁ = e₂ := congrArg Subtype.val hEq
      have hj₁ : j₁ = i := congrArg Prod.snd h₁
      have hj₂ : j₂ = i := congrArg Prod.snd h₂
      exact Subtype.ext (Prod.ext he (hj₁.trans hj₂.symm))
    · rintro ⟨e, he⟩
      exact ⟨⟨(e, i), Prod.ext he rfl⟩, rfl⟩
  face_lift_existsUnique f v' hv' := by
    rcases v' with ⟨v, i⟩
    have hv : v = C.faceBase f := hv'
    subst hv
    refine ⟨(f, i), ⟨rfl, ?_⟩, fun ⟨f₁, j₁⟩ ⟨hf₁, hb₁⟩ ↦ ?_⟩
    · exact faceBase_polygonalComplexOfPaths (C.coverGraph α) (C.Face × Fin n)
        (fun gj ↦ C.rawCoverV α (C.faceBase gj.1) gj.2) (C.rawCoverFaceBoundary α hα)
        (fun gj ↦ by rw [C.length_rawCoverFaceBoundary α hα gj]; exact C.sides_pos gj.1) (f, i)
    · have hf_eq : f₁ = f := hf₁
      subst hf_eq
      have hb_eq : (C.faceBase f₁, j₁) = (C.faceBase f₁, i) := by
        rw [← hb₁]
        exact (faceBase_polygonalComplexOfPaths (C.coverGraph α) (C.Face × Fin n)
          (fun gj ↦ C.rawCoverV α (C.faceBase gj.1) gj.2) (C.rawCoverFaceBoundary α hα)
          (fun gj ↦ by rw [C.length_rawCoverFaceBoundary α hα gj]; exact C.sides_pos gj.1)
          (f₁, j₁)).symm
      exact Prod.ext rfl (Prod.ext_iff.mp hb_eq).2

/-- A positive-degree permutation covering `C.permCover α hα` of a path-connected polygonal
complex `C` realizes to a genuine topological `TauCeti.IsFiniteCover`. -/
theorem isFiniteCover_toRealization_permCover (C : PolygonalComplex.{0, 0, 0}) {n : ℕ} [NeZero n]
    (hC : C.IsPathConnected) (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) :
    TauCeti.IsFiniteCover (C.permCoverCoveringMap α hα).toRealization := by
  have _ : Nonempty (C.permCover α hα).graph.V := ⟨(hC.1.some, 0)⟩
  refine (C.permCoverCoveringMap α hα).isFiniteCover_toRealization hC fun v ↦ ?_
  have heqv : {v' : (C.permCover α hα).graph.V //
      (C.permCoverCoveringMap α hα).mapV v' = v} ≃ Fin n :=
    { toFun v' := v'.val.2
      invFun i := ⟨(v, i), rfl⟩
      left_inv v' := Subtype.ext (Prod.ext v'.property.symm rfl)
      right_inv _ := rfl }
  exact Finite.of_equiv _ heqv.symm

end PolygonalFiniteCover

end TauCeti.PolygonalComplex
