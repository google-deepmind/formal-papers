/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Compact
public import TauCeti.Geometry.Lie.Adjoint.Compact

import PaperLib.Geometry.Lie.BiInvariantSplitting
import PaperLib.Geometry.Lie.IntegralLeaf.Correspondence
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Exponential.Circle
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.ModelTransport
import TauCeti.Geometry.Lie.Prod
import TauCeti.Geometry.Manifold.Instances.PUnit
import TauCeti.Geometry.Manifold.Topology

/-!
# Compact Lie Group Realization and Adjoint-Invariant Form Characterizations

This module proves Bourbaki's Lie-group characterizations of compact real Lie algebras:

1. **Compact Lie group realization** (`LieGroup.isCompact_lieAlgebra_of_compactSpace`,
   `LieGroup.exists_compact_lieGroup_of_isCompact`,
   `LieGroup.isCompact_iff_exists_compact_lieGroup`): a real Lie algebra `𝔤` is compact
   (`LieAlgebra.IsCompact 𝔤`) if and only if it is isomorphic to `LeftInvariantDerivation I G` for a
   compact finite-dimensional smooth real Lie group `G` (and in fact for a compact connected Lie
   group modelled without boundary on a finite-dimensional real normed space).
2. **Finite-component `Ad`-invariant definite form criterion**
   (`LieGroup.finite_connectedComponents_of_compactSpace`,
   `LieGroup.isCompact_lieAlgebra_of_exists_definite_symm_Ad_invariant`,
   `LieGroup.isCompact_lieAlgebra_iff_exists_definite_symm_Ad_invariant`): for a finite-dimensional
   smooth real Lie group `G` with finitely many connected components, `LeftInvariantDerivation I G`
   is compact if and only if it admits a symmetric positive- or negative-definite `Ad`-invariant
   bilinear form.
3. **Intended-domain and sharpness witnesses**
   (`LieGroup.exists_disconnected_compact_lieGroup_ad_invariant_posDef`,
   `LieGroup.exists_infinite_components_not_exists_definite_Ad_invariant`): verification on the
   disconnected compact Lie group `Circle × ℤ/2ℤ` and sharpness when
   `[Finite (ConnectedComponents G)]` is omitted via the dyadic affine group `ℝ ⋊₂ ℤ`.

## Main declarations

* `LieGroup.isCompact_lieAlgebra_of_compactSpace`
* `LieGroup.exists_compact_lieGroup_of_isCompact`
* `LieGroup.isCompact_iff_exists_compact_lieGroup`
* `LieGroup.finite_connectedComponents_of_compactSpace`
* `LieGroup.isCompact_lieAlgebra_of_exists_definite_symm_Ad_invariant`
* `LieGroup.isCompact_lieAlgebra_iff_exists_definite_symm_Ad_invariant`
* `LieGroup.exists_disconnected_compact_lieGroup_ad_invariant_posDef`
* `LieGroup.exists_infinite_components_not_exists_definite_Ad_invariant`

## References

* Lorenzo Mattioli, Adam Sawicki, *On the universality and membership problems for quantum
  gates*, arXiv:2110.04210 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Topology
open scoped ContDiff Manifold Pointwise

namespace LieGroup

open TauCeti TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] ImmersedLieSubgroupData.group
  ImmersedLieSubgroupData.topologicalSpace ImmersedLieSubgroupData.normedAddCommGroup
  ImmersedLieSubgroupData.normedSpace ImmersedLieSubgroupData.finiteDimensional
  ImmersedLieSubgroupData.modelTopology ImmersedLieSubgroupData.chartedSpace
  ImmersedLieSubgroupData.lieGroup ImmersedLieSubgroupData.connectedSpace

/-! ### 1. Compact Lie group realization of compact real Lie algebras -/

section Realization

/-- The Lie algebra `LeftInvariantDerivation I G` of any compact finite-dimensional smooth real Lie
group `G` is compact (`LieAlgebra.IsCompact`). -/
theorem isCompact_lieAlgebra_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] :
    LieAlgebra.IsCompact (LeftInvariantDerivation I G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have hfd : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨B, hinv, hsymm, hpos, _⟩ :=
    exists_posDef_orthogonal_derivedSeries_one_eq_center_of_compactSpace (I := I) (G := G)
  exact ⟨hfd, B, hsymm, hpos, hinv⟩

private lemma isLieAbelian_circle : IsLieAbelian (LeftInvariantDerivation (𝓡 1) Circle) := by
  refine ⟨fun x y ↦ ?_⟩
  let e := circleLieAlgebraEquiv
  have hx : x = e x • e.symm 1 := e.injective (by simp [e])
  have hy : y = e y • e.symm 1 := e.injective (by simp [e])
  rw [hx, hy, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

private theorem exists_compact_abelian_lieGroup (m : ℕ) :
    ∃ (ET : Type) (_ : NormedAddCommGroup ET) (_ : NormedSpace ℝ ET) (_ : FiniteDimensional ℝ ET)
      (HT : Type) (_ : TopologicalSpace HT) (IT : ModelWithCorners ℝ ET HT)
      (GT : Type) (_ : TopologicalSpace GT) (_ : ChartedSpace HT GT) (_ : Group GT)
      (_ : LieGroup IT ∞ GT) (_ : CompactSpace GT) (_ : ConnectedSpace GT),
      IsLieAbelian (LeftInvariantDerivation IT GT) ∧
        Module.finrank ℝ (LeftInvariantDerivation IT GT) = m := by
  induction m with
  | zero =>
    have hsub : Subsingleton (LeftInvariantDerivation 𝓘(ℝ, PUnit.{1}) PUnit.{1}) :=
      LeftInvariantDerivation.subsingleton_punit
    exact ⟨PUnit.{1}, inferInstance, inferInstance, inferInstance, PUnit.{1}, inferInstance,
      𝓘(ℝ, PUnit.{1}), PUnit.{1}, inferInstance, inferInstance, inferInstance, LieGroup.punit,
      inferInstance, inferInstance, ⟨fun _ _ ↦ Subsingleton.elim _ _⟩,
      Module.finrank_zero_of_subsingleton⟩
  | succ m ih =>
    obtain ⟨ET, _, _, _, HT, _, IT, GT, _, _, _, _, _, _, hab, hfin⟩ := ih
    let _ : T2Space GT := IT.t2Space_of_lieGroup ∞
    have _ : FiniteDimensional ℝ (LeftInvariantDerivation IT GT) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 1) Circle) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let e := prodLieEquiv (I := 𝓡 1) (I' := IT) (G := Circle) (G' := GT)
    have habC := isLieAbelian_circle
    have hab' : IsLieAbelian (LeftInvariantDerivation ((𝓡 1).prod IT) (Circle × GT)) := by
      refine ⟨fun x y ↦ e.injective ?_⟩
      change e ⁅x, y⁆ = e 0
      rw [e.map_lie, map_zero]
      exact Prod.ext (LieModule.IsTrivial.trivial _ _) (LieModule.IsTrivial.trivial _ _)
    have hfin' : Module.finrank ℝ (LeftInvariantDerivation ((𝓡 1).prod IT) (Circle × GT)) =
        m + 1 := by
      rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod,
        circleLieAlgebraEquiv.finrank_eq, Module.finrank_self ℝ, hfin, add_comm]
    exact ⟨EuclideanSpace ℝ (Fin 1) × ET, inferInstance, inferInstance, inferInstance,
      ModelProd (EuclideanSpace ℝ (Fin 1)) HT, inferInstance, (𝓡 1).prod IT, Circle × GT,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hab', hfin'⟩

section SemisimpleLeaf

attribute [local instance 100] LieRing.ofAssociativeRing

private def conjCLMLieHom {S : Type*} [AddCommGroup S] [Module ℝ S] {k : ℕ}
    (eV : S ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k)) :
    Module.End ℝ S →ₗ⁅ℝ⁆ (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) where
  toFun f := LinearMap.toContinuousLinearMap (eV.conj f)
  map_add' f g := by apply ContinuousLinearMap.ext; intro v; exact map_add eV _ _
  map_smul' r f := by apply ContinuousLinearMap.ext; intro v; exact map_smul eV r _
  map_lie' {f g} := by
    apply ContinuousLinearMap.ext
    intro v
    change eV (⁅f, g⁆ (eV.symm v)) =
      eV (f (eV.symm (eV (g (eV.symm v))))) - eV (g (eV.symm (eV (f (eV.symm v)))))
    rw [eV.symm_apply_apply, eV.symm_apply_apply, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, map_sub]
    rfl

private lemma injective_conjCLMLieHom {S : Type*} [AddCommGroup S] [Module ℝ S] {k : ℕ}
    (eV : S ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k)) : Function.Injective (conjCLMLieHom eV) := by
  intro f g hfg
  apply eV.conj.injective
  apply LinearMap.ext
  intro v
  exact DFunLike.congr_fun hfg v

private lemma center_eq_bot_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂)
    (hc : LieAlgebra.center ℝ L₂ = ⊥) : LieAlgebra.center ℝ L₁ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hx₂ : e x ∈ LieAlgebra.center ℝ L₂ := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    obtain ⟨y', rfl⟩ := e.surjective y
    change ⁅e y', e x⁆ = 0
    rw [← e.map_lie, (LieModule.mem_maxTrivSubmodule ℝ L₁ L₁ x).mp hx y', map_zero]
  rw [hc, LieSubmodule.mem_bot] at hx₂
  exact e.injective (hx₂.trans (map_zero e).symm)

private theorem exists_compact_semisimple_lieGroup {S : Type*} [LieRing S] [LieAlgebra ℝ S]
    [LieAlgebra.IsCompact S] (hcenter : LieAlgebra.center ℝ S = ⊥) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace E G) (_ : Group G)
      (_ : LieGroup 𝓘(ℝ, E) ∞ G) (_ : CompactSpace G) (_ : ConnectedSpace G),
      Nonempty (LeftInvariantDerivation 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ S) := by
  let k := Module.finrank ℝ S
  let V := EuclideanSpace ℝ (Fin k)
  let eV : S ≃ₗ[ℝ] V :=
    LinearEquiv.ofFinrankEq S V (by rw [finrank_euclideanSpace_fin])
  have had_inj : Function.Injective (LieAlgebra.ad ℝ S) := by
    intro x y hxy
    have h0 : x - y ∈ LieAlgebra.center ℝ S := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro z
      rw [← lie_skew, sub_lie, ← LieAlgebra.ad_apply (R := ℝ), ← LieAlgebra.ad_apply (R := ℝ),
        hxy, sub_self, neg_zero]
    rw [hcenter, LieSubmodule.mem_bot, sub_eq_zero] at h0
    exact h0
  let uEquiv := (unitsLieAlgebraLieEquiv (R := V →L[ℝ] V)).symm
  let ρ : S →ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, V →L[ℝ] V) (V →L[ℝ] V)ˣ :=
    uEquiv.toLieHom.comp ((conjCLMLieHom eV).comp (LieAlgebra.ad ℝ S))
  have hρ_inj : Function.Injective ρ := fun x y hxy ↦
    had_inj (injective_conjCLMLieHom eV (uEquiv.injective hxy))
  let S_clm := ρ.range
  let eS : S ≃ₗ⁅ℝ⁆ S_clm := LieEquiv.ofInjective ρ hρ_inj
  let d := S_clm.integralLeafImmersedData (I := 𝓘(ℝ, V →L[ℝ] V))
  have hrange : d.lieMapToHom.range = S_clm :=
    S_clm.range_lieMapToHom_integralLeafImmersedData (I := 𝓘(ℝ, V →L[ℝ] V))
  let edX : LeftInvariantDerivation d.I' d.X ≃ₗ⁅ℝ⁆ S_clm :=
    (LieEquiv.ofInjective d.lieMapToHom d.injective_lieMapToHom).trans
      (LieEquiv.ofEq _ _ (congrArg SetLike.coe hrange))
  let _ : ChartedSpace d.E' (BoundarylessModel d.I' d.X) :=
    BoundarylessModel.interiorChartedSpace d.I'
  let _ : LieGroup 𝓘(ℝ, d.E') ∞ (BoundarylessModel d.I' d.X) :=
    BoundarylessModel.interiorLieGroup d.I'
  let eR : LeftInvariantDerivation 𝓘(ℝ, d.E') (BoundarylessModel d.I' d.X) ≃ₗ⁅ℝ⁆ S :=
    (BoundarylessModel.interiorLieEquiv d.I' (M := d.X)).symm.trans (edX.trans eS.symm)
  let _ : T2Space (BoundarylessModel d.I' d.X) := (𝓘(ℝ, d.E')).t2Space_of_lieGroup ∞
  let eGrp : GroupLieAlgebra 𝓘(ℝ, d.E') (BoundarylessModel d.I' d.X) ≃ₗ⁅ℝ⁆ S :=
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, d.E'))
      (G := BoundarylessModel d.I' d.X) BoundarylessManifold.isInteriorPoint).symm.trans eR
  have hcenterG :
      LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, d.E') (BoundarylessModel d.I' d.X)) = ⊥ :=
    center_eq_bot_of_lieEquiv eGrp hcenter
  have hBG :
      ∃ B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, d.E') (BoundarylessModel d.I' d.X)),
        B.IsSymm ∧ B.toQuadraticMap.PosDef ∧
          B.lieInvariant (GroupLieAlgebra 𝓘(ℝ, d.E') (BoundarylessModel d.I' d.X)) :=
    (LieAlgebra.isCompact_of_equiv eGrp.symm).exists_posDef_lieInvariant
  have hcompR : CompactSpace (BoundarylessModel d.I' d.X) :=
    compactSpace_of_center_eq_bot_of_exists_posDef_lieInvariant (I := 𝓘(ℝ, d.E'))
      (G := BoundarylessModel d.I' d.X) hcenterG hBG
  exact ⟨d.E', inferInstance, inferInstance, inferInstance, BoundarylessModel d.I' d.X,
    inferInstance, inferInstance, inferInstance, inferInstance, hcompR, inferInstance, ⟨eR⟩⟩

end SemisimpleLeaf

/-- **Bourbaki's compact Lie group realization theorem (converse)**: every compact real Lie algebra
`𝔤` is isomorphic to `LeftInvariantDerivation 𝓘(ℝ, E) G` for a compact connected finite-dimensional
smooth real Lie group `G` modelled without boundary on `E`. -/
theorem exists_compact_lieGroup_of_isCompact
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [LieAlgebra.IsCompact 𝔤] :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace E G) (_ : Group G)
      (_ : LieGroup 𝓘(ℝ, E) ∞ G) (_ : CompactSpace G) (_ : ConnectedSpace G),
      Nonempty (LeftInvariantDerivation 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ 𝔤) := by
  let Z := LieAlgebra.center ℝ 𝔤
  let S := LieAlgebra.derivedSeries ℝ 𝔤 1
  have _ : LieAlgebra.IsKilling ℝ S := TauCeti.isKilling_derivedSeries
  have _ : LieAlgebra.IsCompact S :=
    inferInstanceAs (LieAlgebra.IsCompact (LieAlgebra.derivedSeries ℝ 𝔤 1).toLieSubalgebra)
  obtain ⟨ES, _, _, _, GS, _, _, _, _, _, _, ⟨eS⟩⟩ :=
    exists_compact_semisimple_lieGroup (S := S) (LieAlgebra.center_eq_bot ℝ S)
  let m := Module.finrank ℝ Z
  obtain ⟨ET, _, _, _, HT, _, IT, GT, _, _, _, _, _, _, habT, hfinT⟩ :=
    exists_compact_abelian_lieGroup m
  let _ : T2Space GT := IT.t2Space_of_lieGroup ∞
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation IT GT) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have habZ : IsLieAbelian Z :=
    ⟨fun x y ↦ Subtype.ext ((LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 y.val).mp y.property x.val)⟩
  let linZ := LinearEquiv.ofFinrankEq (LeftInvariantDerivation IT GT) Z hfinT
  let eZ : LeftInvariantDerivation IT GT ≃ₗ⁅ℝ⁆ Z :=
    { linZ with
      map_lie' := by
        intro x y
        change linZ ⁅x, y⁆ = ⁅linZ x, linZ y⁆
        rw [LieModule.IsTrivial.trivial, LieModule.IsTrivial.trivial, map_zero] }
  let Iprod := IT.prod 𝓘(ℝ, ES)
  let Gprod := GT × GS
  let _ : ChartedSpace (ET × ES) (BoundarylessModel Iprod Gprod) :=
    BoundarylessModel.interiorChartedSpace Iprod
  let _ : LieGroup 𝓘(ℝ, ET × ES) ∞ (BoundarylessModel Iprod Gprod) :=
    BoundarylessModel.interiorLieGroup Iprod
  let linZS := eZ.toLinearEquiv.prodCongr eS.toLinearEquiv
  let eZS : (LeftInvariantDerivation IT GT × LeftInvariantDerivation 𝓘(ℝ, ES) GS) ≃ₗ⁅ℝ⁆ (Z × S) :=
    { linZS with
      map_lie' := fun {p q} ↦ Prod.ext (eZ.map_lie p.1 q.1) (eS.map_lie p.2 q.2) }
  let eProd : LeftInvariantDerivation Iprod Gprod ≃ₗ⁅ℝ⁆ (Z × S) :=
    (prodLieEquiv (I := IT) (I' := 𝓘(ℝ, ES)) (G := GT) (G' := GS)).trans eZS
  let eTot : LeftInvariantDerivation 𝓘(ℝ, ET × ES) (BoundarylessModel Iprod Gprod) ≃ₗ⁅ℝ⁆ 𝔤 :=
    (BoundarylessModel.interiorLieEquiv Iprod (M := Gprod)).symm.trans
      (eProd.trans (TauCeti.centerDerivedEquiv ℝ 𝔤).symm)
  exact ⟨ET × ES, inferInstance, inferInstance, inferInstance, BoundarylessModel Iprod Gprod,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨eTot⟩⟩

/-- **Bourbaki's compact Lie group characterization of compact real Lie algebras**: a real Lie
algebra `𝔤` is compact (`LieAlgebra.IsCompact 𝔤`) if and only if there exists a compact
finite-dimensional smooth real Lie group `G` whose Lie algebra `LeftInvariantDerivation I G` is
isomorphic to `𝔤`. -/
theorem isCompact_iff_exists_compact_lieGroup {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] :
    LieAlgebra.IsCompact 𝔤 ↔
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
        (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H)
        (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace H G) (_ : Group G)
        (_ : LieGroup I ∞ G) (_ : CompactSpace G),
        Nonempty (LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ 𝔤) := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · obtain ⟨E, _, _, _, G, _, _, _, _, _, _, ⟨e⟩⟩ := exists_compact_lieGroup_of_isCompact (𝔤 := 𝔤)
    exact ⟨E, inferInstance, inferInstance, inferInstance, E, inferInstance, 𝓘(ℝ, E), G,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨e⟩⟩
  · rintro ⟨E, _, _, _, H, _, I, G, _, _, _, _, _, ⟨e⟩⟩
    have : LieAlgebra.IsCompact (LeftInvariantDerivation I G) :=
      isCompact_lieAlgebra_of_compactSpace (I := I) (G := G)
    exact LieAlgebra.isCompact_of_equiv e

end Realization

/-! ### 2. Finite-component Lie group `Ad`-invariant definite form characterization -/

section AdInvariantForm

/-- Every compact smooth real Lie group `G` has finitely many connected components. -/
theorem finite_connectedComponents_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] :
    Finite (ConnectedComponents G) := by
  have _ : LocallyPathConnectedSpace G := I.locallyPathConnectedSpace_of_chartedSpace G
  infer_instance

/-- If the Lie algebra `LeftInvariantDerivation I G` of a finite-dimensional smooth real Lie group
`G` admits a symmetric positive- or negative-definite `Ad`-invariant bilinear form, then
`LeftInvariantDerivation I G` is compact (without any component-finiteness hypothesis on `G`). -/
theorem isCompact_lieAlgebra_of_exists_definite_symm_Ad_invariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (hB : ∃ B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G),
      B.IsSymm ∧
      ((∀ x, x ≠ 0 → 0 < B x x) ∨ (∀ x, x ≠ 0 → B x x < 0)) ∧
      ∀ (g : G) (x y : LeftInvariantDerivation I G),
        B (Ad (I := I) g x) (Ad (I := I) g y) = B x y) :
    LieAlgebra.IsCompact (LeftInvariantDerivation I G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have hfd : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨B, hsymm, hdef, hAd⟩ := hB
  rcases hdef with hpos | hneg
  · have hrep : Representation.IsInvariantForm
        (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation B :=
      Representation.isInvariantForm_iff.mpr fun g x y ↦ by
        rw [ContRepresentation.toRepresentation_apply, ContRepresentation.toRepresentation_apply,
          continuousAdjointRepresentation_apply, continuousAdjointRepresentation_apply]
        exact hAd g x y
    exact ⟨hfd, B, hsymm, B.posDef_toQuadraticMap_iff.mpr hpos,
      lieInvariant_of_isInvariantForm hrep⟩
  · have hrep : Representation.IsInvariantForm
        (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation (-B) :=
      Representation.isInvariantForm_iff.mpr fun g x y ↦ by
        rw [ContRepresentation.toRepresentation_apply, ContRepresentation.toRepresentation_apply,
          continuousAdjointRepresentation_apply, continuousAdjointRepresentation_apply]
        simp only [LinearMap.neg_apply, neg_inj]
        exact hAd g x y
    exact ⟨hfd, -B, hsymm.neg,
      (-B).posDef_toQuadraticMap_iff.mpr (fun x hx ↦ neg_pos.mpr (hneg x hx)),
      lieInvariant_of_isInvariantForm hrep⟩

private lemma lieInvariant_imp_Ad_invariant_on_connectedComponentOfOne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [IsTopologicalGroup G] {B₀ : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
    (hinv : B₀.lieInvariant (LeftInvariantDerivation I G)) :
    ∀ g ∈ Subgroup.connectedComponentOfOne G, ∀ x y : LeftInvariantDerivation I G,
      B₀ (Ad (I := I) g x) (Ad (I := I) g y) = B₀ x y := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let _ : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  let _ : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let S : Subgroup G :=
    { carrier := {g : G | ∀ x y, B₀ (Ad (I := I) g x) (Ad (I := I) g y) = B₀ x y}
      one_mem' := fun x y ↦ by simp
      mul_mem' := fun {a b} ha hb x y ↦ by
        simp only [map_mul, LieEquiv.mul_eq_trans, LieEquiv.trans_apply]; rw [ha, hb]
      inv_mem' := fun {a} ha x y ↦ by
        have h := ha (Ad (I := I) a⁻¹ x) (Ad (I := I) a⁻¹ y)
        have hcancel (z : LeftInvariantDerivation I G) : Ad (I := I) a (Ad (I := I) a⁻¹ z) = z := by
          rw [map_inv, LieEquiv.inv_eq_symm, LieEquiv.apply_symm_apply]
        rw [hcancel, hcancel] at h
        exact h.symm }
  have hexp_le : Subgroup.closure (range (lieExp (I := I) (G := G))) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨X, rfl⟩ x y
    let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint
    let B_tan : LinearMap.BilinForm ℝ (GroupLieAlgebra I G) :=
      B₀.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
    let b : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ := B_tan.toContinuousBilinearMap
    have hb_inv : b.toBilinForm.lieInvariant (GroupLieAlgebra I G) := fun u v w ↦ by
      change B₀ (e.symm ⁅u, v⁆) (e.symm w) = -B₀ (e.symm v) (e.symm ⁅u, w⁆)
      rw [e.symm.map_lie, e.symm.map_lie]
      exact hinv (e.symm u) (e.symm v) (e.symm w)
    let X' := e X; let x' := e x; let y' := e y
    let f : ℝ → ℝ := fun t ↦
      b (tangentAd (I := I) (mulInvariantExp (I := I) (G := G) (t • X')) x')
        (tangentAd (I := I) (mulInvariantExp (I := I) (G := G) (t • X')) y')
    have hf_deriv : ∀ t₀ : ℝ, HasDerivAt f 0 t₀ := fun t₀ ↦ by
      let u₀ := tangentAd (I := I) (mulInvariantExp (I := I) (G := G) (t₀ • X')) x'
      let v₀ := tangentAd (I := I) (mulInvariantExp (I := I) (G := G) (t₀ • X')) y'
      let g₀ : ℝ → ℝ := fun s ↦
        b (tangentAd (I := I) (mulInvariantExp (I := I) (G := G) (s • X')) u₀)
          (tangentAd (I := I) (mulInvariantExp (I := I) (G := G) (s • X')) v₀)
      have h0 := b.hasDerivAt_tangentAd_mulInvariantExp_smul_zero X' u₀ v₀
      have hskew : b u₀ ⁅X', v₀⁆ + b ⁅X', u₀⁆ v₀ = 0 := by
        have hi := hb_inv X' u₀ v₀
        simp only [ContinuousLinearMap.toBilinForm_apply] at hi
        linarith
      let subFun : ℝ → ℝ := fun t ↦ t - t₀
      have h0' : HasDerivAt g₀ 0 (subFun t₀) := by
        dsimp only [subFun]
        rw [sub_self]
        exact h0.congr_deriv hskew
      have hsub : HasDerivAt subFun 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
      have hshift : HasDerivAt (g₀ ∘ subFun) (0 * 1) t₀ := h0'.comp t₀ hsub
      rw [zero_mul] at hshift
      refine hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [Function.comp_apply, f, g₀, u₀, v₀, subFun]
      have hexp_add : mulInvariantExp (I := I) (G := G) (t • X') =
          mulInvariantExp ((t - t₀) • X') * mulInvariantExp (t₀ • X') := by
        rw [← mulInvariantOneParameterSubgroup_eq_mulInvariantExp_smul,
          ← mulInvariantOneParameterSubgroup_eq_mulInvariantExp_smul,
          ← mulInvariantOneParameterSubgroup_eq_mulInvariantExp_smul,
          ← map_mul, ← ofAdd_add, sub_add_cancel]
      rw [hexp_add, map_mul, LieEquiv.mul_eq_trans, LieEquiv.trans_apply, LieEquiv.trans_apply]
    have hconst : f 1 = f 0 :=
      is_const_of_deriv_eq_zero (fun t ↦ (hf_deriv t).differentiableAt)
        (fun t ↦ (hf_deriv t).deriv) 1 0
    have hf1 : f 1 = B₀ (Ad (I := I) (lieExp (I := I) X) x)
        (Ad (I := I) (lieExp (I := I) X) y) := by
      change B₀ (e.symm (tangentAd (I := I) (mulInvariantExp ((1 : ℝ) • e X)) (e x)))
        (e.symm (tangentAd (I := I) (mulInvariantExp ((1 : ℝ) • e X)) (e y))) = _
      have hexpX : mulInvariantExp (I := I) (G := G) (e X) = lieExp (I := I) X := by
        rw [lieExp_eq_mulInvariantExp, ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
      rw [one_smul, hexpX, ← leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
        ← leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
        e.symm_apply_apply, e.symm_apply_apply]
    have hf0 : f 0 = B₀ x y := by
      change B₀ (e.symm (tangentAd (I := I) (mulInvariantExp ((0 : ℝ) • e X)) (e x)))
        (e.symm (tangentAd (I := I) (mulInvariantExp ((0 : ℝ) • e X)) (e y))) = _
      rw [zero_smul, mulInvariantExp_zero, map_one, LieEquiv.one_eq_refl, LieEquiv.refl_apply,
        LieEquiv.refl_apply, e.symm_apply_apply, e.symm_apply_apply]
    exact hf1.symm.trans (hconst.trans hf0)
  rw [closure_range_lieExp_eq_connectedComponentOfOne (I := I) (G := G)] at hexp_le
  exact fun g hg ↦ hexp_le hg

private lemma finite_quotient_connectedComponentOfOne {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [Finite (ConnectedComponents G)] :
    Finite (G ⧸ Subgroup.connectedComponentOfOne G) := by
  let φ : G ⧸ Subgroup.connectedComponentOfOne G → ConnectedComponents G :=
    Quotient.lift ConnectedComponents.mk fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ connectedComponent (1 : G) := QuotientGroup.leftRel_apply.mp hab
      have hb : b ∈ connectedComponent a := by
        have hsmul : a • connectedComponent (1 : G) = connectedComponent a := by
          rw [smul_connectedComponent, mul_one]
        rw [← hsmul, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
        exact hmem
      exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hb)
  refine Finite.of_injective φ ?_
  intro q₁ q₂ hq
  induction q₁ using QuotientGroup.induction_on with | H g₁ => ?_
  induction q₂ using QuotientGroup.induction_on with | H g₂ => ?_
  have hcc : connectedComponent g₁ = connectedComponent g₂ :=
    ConnectedComponents.coe_eq_coe.mp hq
  have hg₂ : g₂ ∈ g₁ • connectedComponent (1 : G) := by
    rw [smul_connectedComponent, mul_one, hcc]; exact mem_connectedComponent
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hg₂
  exact QuotientGroup.eq.mpr hg₂

/-- **Bourbaki's finite-component Lie group characterization**: for a finite-dimensional smooth real
Lie group `G` with finitely many connected components (`[Finite (ConnectedComponents G)]`), its Lie
algebra `LeftInvariantDerivation I G` is compact if and only if it admits a symmetric positive- or
negative-definite `Ad`-invariant bilinear form. -/
theorem isCompact_lieAlgebra_iff_exists_definite_symm_Ad_invariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [Finite (ConnectedComponents G)] :
    LieAlgebra.IsCompact (LeftInvariantDerivation I G) ↔
      ∃ B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G),
        B.IsSymm ∧
        ((∀ x, x ≠ 0 → 0 < B x x) ∨ (∀ x, x ≠ 0 → B x x < 0)) ∧
        ∀ (g : G) (x y : LeftInvariantDerivation I G),
          B (Ad (I := I) g x) (Ad (I := I) g y) = B x y := by
  refine ⟨fun hc ↦ ?_, isCompact_lieAlgebra_of_exists_definite_symm_Ad_invariant⟩
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let L := LeftInvariantDerivation I G
  obtain ⟨B₀, hsymm₀, hpos₀, hinv₀⟩ := hc.exists_posDef_lieInvariant
  have hpos₀' := B₀.posDef_toQuadraticMap_iff.mp hpos₀
  have hG₀ := lieInvariant_imp_Ad_invariant_on_connectedComponentOfOne (I := I) hinv₀
  have hfinQ : Finite (G ⧸ Subgroup.connectedComponentOfOne G) :=
    finite_quotient_connectedComponentOfOne
  let _ : Fintype (G ⧸ Subgroup.connectedComponentOfOne G) := Fintype.ofFinite _
  let term : G ⧸ Subgroup.connectedComponentOfOne G → LinearMap.BilinForm ℝ L :=
    Quotient.lift
      (fun g : G ↦ B₀.compl₁₂ (Ad (I := I) g⁻¹).toLinearMap (Ad (I := I) g⁻¹).toLinearMap)
      fun a b hab ↦ by
        ext x y
        change B₀ (Ad (I := I) a⁻¹ x) (Ad (I := I) a⁻¹ y) =
          B₀ (Ad (I := I) b⁻¹ x) (Ad (I := I) b⁻¹ y)
        have hmem : a⁻¹ * b ∈ Subgroup.connectedComponentOfOne G :=
          QuotientGroup.leftRel_apply.mp hab
        have hinv_mem : (a⁻¹ * b)⁻¹ ∈ Subgroup.connectedComponentOfOne G :=
          (Subgroup.connectedComponentOfOne G).inv_mem hmem
        have hb_inv : b⁻¹ = (a⁻¹ * b)⁻¹ * a⁻¹ := by group
        rw [hb_inv, map_mul, LieEquiv.mul_eq_trans, LieEquiv.trans_apply, LieEquiv.trans_apply,
          hG₀ _ hinv_mem]
  let B : LinearMap.BilinForm ℝ L := ∑ q : G ⧸ Subgroup.connectedComponentOfOne G, term q
  have hB_apply (x y : L) : B x y = ∑ q, term q x y := by
    simp [B, LinearMap.sum_apply]
  have hsymm : B.IsSymm := ⟨fun x y ↦ by
    rw [hB_apply, hB_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on with | H g => ?_
    exact hsymm₀.eq _ _⟩
  have hpos : ∀ x : L, x ≠ 0 → 0 < B x x := fun x hx ↦ by
    rw [hB_apply]
    have hnonneg : ∀ q : G ⧸ Subgroup.connectedComponentOfOne G, 0 ≤ term q x x := fun q ↦ by
      induction q using QuotientGroup.induction_on with | H g => ?_
      change 0 ≤ B₀ (Ad (I := I) g⁻¹ x) (Ad (I := I) g⁻¹ x)
      by_cases hgx : Ad (I := I) g⁻¹ x = 0
      · rw [hgx, map_zero]
      · exact (hpos₀' _ hgx).le
    have hone_pos : 0 < term (1 : G ⧸ Subgroup.connectedComponentOfOne G) x x := by
      change 0 < B₀ (Ad (I := I) (1 : G)⁻¹ x) (Ad (I := I) (1 : G)⁻¹ x)
      simp only [inv_one, map_one, LieEquiv.one_eq_refl, LieEquiv.refl_apply]
      exact hpos₀' x hx
    exact Finset.sum_pos' (fun q _ ↦ hnonneg q) ⟨1, Finset.mem_univ 1, hone_pos⟩
  have hAd : ∀ (g : G) (x y : L), B (Ad (I := I) g x) (Ad (I := I) g y) = B x y := fun g x y ↦ by
    rw [hB_apply, hB_apply]
    refine (Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk g :
        G ⧸ Subgroup.connectedComponentOfOne G))
      (fun q ↦ term (Equiv.mulLeft (QuotientGroup.mk g) q) (Ad (I := I) g x) (Ad (I := I) g y))
      (fun q ↦ term q (Ad (I := I) g x) (Ad (I := I) g y)) (fun _ ↦ rfl)).symm.trans ?_
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on with | H h => ?_
    change B₀ (Ad (I := I) (g * h)⁻¹ (Ad (I := I) g x))
        (Ad (I := I) (g * h)⁻¹ (Ad (I := I) g y)) =
      B₀ (Ad (I := I) h⁻¹ x) (Ad (I := I) h⁻¹ y)
    have hcancel (z : L) : Ad (I := I) g⁻¹ (Ad (I := I) g z) = z := by
      rw [map_inv, LieEquiv.inv_eq_symm, LieEquiv.symm_apply_apply]
    rw [mul_inv_rev, map_mul, LieEquiv.mul_eq_trans, LieEquiv.trans_apply, LieEquiv.trans_apply,
      hcancel, hcancel]
  exact ⟨B, hsymm, Or.inl hpos, hAd⟩

end AdInvariantForm

/-! ### 3. Disconnected compact witness and infinite-component sharpness witness -/

section Witnesses

private lemma mem_contDiffGroupoid_self_of_contMDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : OpenPartialHomeomorph E E}
    (h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source)
    (h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.symm.source) :
    φ ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
  have h2' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target := φ.symm_source ▸ h2
  have hmem :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn (M := E) (I := 𝓘(ℝ, E)) φ h1 h2'
  have hcomp := StructureGroupoid.compatible_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (0 : E)) hmem
  simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_trans] using hcomp

@[ext]
private structure Z2Group where
  val : Bool

private instance instGroupZ2Group : Group Z2Group where
  mul a b := ⟨xor a.val b.val⟩
  one := ⟨false⟩
  inv a := a
  mul_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun ⟨a⟩ ↦ by cases a <;> rfl
  mul_one := fun ⟨a⟩ ↦ by cases a <;> rfl
  inv_mul_cancel := fun ⟨a⟩ ↦ by cases a <;> rfl

private instance instTopologicalSpaceZ2Group : TopologicalSpace Z2Group := ⊥

private instance instDiscreteTopologyZ2Group : DiscreteTopology Z2Group := ⟨rfl⟩

private instance instFiniteZ2Group : Finite Z2Group :=
  Finite.of_injective Z2Group.val fun _ _ h ↦ Z2Group.ext h

private instance instCompactSpaceZ2Group : CompactSpace Z2Group := Finite.compactSpace

private def z2Chart (a : Z2Group) : OpenPartialHomeomorph Z2Group PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := a
  source := {a}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := rfl
  left_inv' _ ha := ha.symm
  right_inv' _ _ := rfl
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

private instance instChartedSpaceZ2Group : ChartedSpace PUnit.{1} Z2Group where
  atlas := Set.range z2Chart
  chartAt := z2Chart
  mem_chart_source _ := rfl
  chart_mem_atlas a := ⟨a, rfl⟩

private instance instIsManifoldZ2Group : IsManifold 𝓘(ℝ, PUnit.{1}) ∞ Z2Group where
  compatible {_ _} _ _ := by
    have hid : ∀ f : OpenPartialHomeomorph PUnit.{1} PUnit.{1},
        ContMDiffOn 𝓘(ℝ, PUnit.{1}) 𝓘(ℝ, PUnit.{1}) ∞ f f.source :=
      fun _ ↦ contMDiffOn_id.congr fun _ _ ↦ rfl
    exact mem_contDiffGroupoid_self_of_contMDiffOn (hid _) (hid _)

private instance instLieGroupZ2Group : LieGroup 𝓘(ℝ, PUnit.{1}) ∞ Z2Group where
  contMDiff_mul := fun ⟨a, b⟩ ↦ (contMDiffAt_const (c := a * b)).congr_of_eventuallyEq <| by
    filter_upwards [((isOpen_discrete ({a} : Set Z2Group)).prod
      (isOpen_discrete ({b} : Set Z2Group))).mem_nhds ⟨rfl, rfl⟩] with ⟨a', b'⟩ ⟨ha, hb⟩
    dsimp only at ha hb
    change a' * b' = a * b
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  contMDiff_inv := fun a ↦ (contMDiffAt_const (c := a⁻¹)).congr_of_eventuallyEq <| by
    filter_upwards [(isOpen_discrete ({a} : Set Z2Group)).mem_nhds rfl] with a' ha
    rw [Set.mem_singleton_iff.mp ha]

/-- **Disconnected compact Lie group witness** (`Circle × ℤ/2ℤ`): there exists a compact,
disconnected 1-dimensional smooth real Lie group `G` with finitely many connected components and
nontrivial Lie algebra `LeftInvariantDerivation I G` that is compact and admits a symmetric
positive-definite `Ad`-invariant bilinear form. -/
theorem exists_disconnected_compact_lieGroup_ad_invariant_posDef :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H)
      (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace H G) (_ : Group G)
      (_ : LieGroup I ∞ G),
      CompactSpace G ∧ ¬ ConnectedSpace G ∧ Finite (ConnectedComponents G) ∧
      Nontrivial (LeftInvariantDerivation I G) ∧
      LieAlgebra.IsCompact (LeftInvariantDerivation I G) ∧
      ∃ B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G),
        B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧
        ∀ (g : G) (x y : LeftInvariantDerivation I G),
          B (Ad (I := I) g x) (Ad (I := I) g y) = B x y := by
  let I := (𝓡 1).prod 𝓘(ℝ, PUnit.{1})
  let G := Circle × Z2Group
  let _ : LieGroup 𝓘(ℝ, PUnit.{1}) ∞ Z2Group := instLieGroupZ2Group
  let _ : T2Space Z2Group := (𝓘(ℝ, PUnit.{1})).t2Space_of_lieGroup ∞
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have hnot_conn : ¬ ConnectedSpace G := by
    intro _
    let U : Set G := Prod.snd ⁻¹' ({⟨false⟩} : Set Z2Group)
    have hclopen : IsClopen U :=
      ⟨(isClosed_discrete _).preimage continuous_snd, (isOpen_discrete _).preimage continuous_snd⟩
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · have h0 : ((1 : Circle), (⟨false⟩ : Z2Group)) ∈ U := rfl
      rw [hemp] at h0; exact h0
    · have h1 : ((1 : Circle), (⟨true⟩ : Z2Group)) ∈ U := by rw [huniv]; trivial
      exact Bool.false_ne_true (congrArg Z2Group.val h1).symm
  have hfin : Finite (ConnectedComponents G) :=
    finite_connectedComponents_of_compactSpace (I := I) (G := G)
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 1) Circle) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, PUnit.{1}) Z2Group) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have h0 : Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, PUnit.{1}) Z2Group) = 0 := by
    rw [finrank_leftInvariantDerivation_eq_modelVectorSpace BoundarylessManifold.isInteriorPoint,
      Module.finrank_zero_of_subsingleton]
  have hfin1 : Module.finrank ℝ (LeftInvariantDerivation I G) = 1 := by
    rw [(prodLieEquiv (I := 𝓡 1) (I' := 𝓘(ℝ, PUnit.{1}))
        (G := Circle) (G' := Z2Group)).toLinearEquiv.finrank_eq,
      Module.finrank_prod, circleLieAlgebraEquiv.finrank_eq, Module.finrank_self ℝ, h0, add_zero]
  have hnontriv : Nontrivial (LeftInvariantDerivation I G) :=
    ⟨(Module.finBasisOfFinrankEq ℝ _ hfin1) 0, 0,
      (Module.finBasisOfFinrankEq ℝ _ hfin1).ne_zero 0⟩
  have hcL : LieAlgebra.IsCompact (LeftInvariantDerivation I G) :=
    isCompact_lieAlgebra_of_compactSpace (I := I) (G := G)
  obtain ⟨B, hsymm, hpos | hneg, hAd⟩ :=
    (isCompact_lieAlgebra_iff_exists_definite_symm_Ad_invariant (I := I) (G := G)).mp hcL
  · exact ⟨_, inferInstance, inferInstance, inferInstance, _, inferInstance, I, G, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, hnot_conn, hfin, hnontriv, hcL,
      B, hsymm, hpos, hAd⟩
  · exact ⟨_, inferInstance, inferInstance, inferInstance, _, inferInstance, I, G, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, hnot_conn, hfin, hnontriv, hcL,
      -B, hsymm.neg, fun x hx ↦ neg_pos.mpr (hneg x hx),
      fun g x y ↦ by simp only [LinearMap.neg_apply, neg_inj]; exact hAd g x y⟩

section DyadicAffineWitness

@[ext]
private structure DyadicAff where
  n : ℤ
  x : ℝ

private instance instGroupDyadicAff : Group DyadicAff where
  mul a b := ⟨a.n + b.n, a.x + (2 : ℝ) ^ a.n * b.x⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.n, -((2 : ℝ) ^ (-a.n) * a.x)⟩
  mul_assoc a b c := by
    ext
    · exact add_assoc a.n b.n c.n
    · change (a.x + (2 : ℝ) ^ a.n * b.x) + (2 : ℝ) ^ (a.n + b.n) * c.x =
        a.x + (2 : ℝ) ^ a.n * (b.x + (2 : ℝ) ^ b.n * c.x)
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  one_mul a := by
    ext
    · exact zero_add a.n
    · change (0 : ℝ) + (2 : ℝ) ^ (0 : ℤ) * a.x = a.x; norm_num
  mul_one a := by
    ext
    · exact add_zero a.n
    · change a.x + (2 : ℝ) ^ a.n * 0 = a.x; ring
  inv_mul_cancel a := by
    ext
    · exact neg_add_cancel a.n
    · change -((2 : ℝ) ^ (-a.n) * a.x) + (2 : ℝ) ^ (-a.n) * a.x = 0; ring

private instance instTopologicalSpaceDyadicAff : TopologicalSpace DyadicAff :=
  TopologicalSpace.induced (fun a : DyadicAff ↦ (a.n, a.x)) inferInstance

private def dyadicPairHomeomorph : DyadicAff ≃ₜ ℤ × ℝ where
  toFun a := (a.n, a.x)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private def dyadicChart (k : ℤ) : OpenPartialHomeomorph DyadicAff ℝ where
  toFun a := a.x
  invFun x := ⟨k, x⟩
  source := {a | a.n = k}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := rfl
  left_inv' _ ha := DyadicAff.ext ha.symm rfl
  right_inv' _ _ := rfl
  open_source := (isOpen_discrete ({k} : Set ℤ)).preimage
    (continuous_fst.comp dyadicPairHomeomorph.continuous)
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_snd.comp dyadicPairHomeomorph.continuous).continuousOn
  continuousOn_invFun := (dyadicPairHomeomorph.symm.continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn

private instance instChartedSpaceDyadicAff : ChartedSpace ℝ DyadicAff where
  atlas := Set.range dyadicChart
  chartAt a := dyadicChart a.n
  mem_chart_source _ := rfl
  chart_mem_atlas a := ⟨a.n, rfl⟩

private instance instIsManifoldDyadicAff : IsManifold 𝓘(ℝ, ℝ) ∞ DyadicAff where
  compatible {e e'} he he' := by
    obtain ⟨k, rfl⟩ := he
    obtain ⟨l, rfl⟩ := he'
    by_cases hkl : k = l
    · subst hkl
      have hid : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ((dyadicChart k).symm.trans (dyadicChart k))
          ((dyadicChart k).symm.trans (dyadicChart k)).source :=
        contMDiffOn_id.congr fun _ _ ↦ rfl
      refine mem_contDiffGroupoid_self_of_contMDiffOn hid ?_
      simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] using hid
    · refine ContDiffGroupoid.mem_of_source_eq_empty _ (eq_empty_of_forall_notMem ?_)
      rintro z ⟨-, hz⟩
      exact hkl hz

private instance instLieGroupDyadicAff : LieGroup 𝓘(ℝ, ℝ) ∞ DyadicAff where
  contMDiff_mul := by
    rintro ⟨a, b⟩
    have hopen : IsOpen {p : DyadicAff × DyadicAff | p.1.n = a.n ∧ p.2.n = b.n} :=
      ((dyadicChart a.n).open_source.preimage continuous_fst).inter
        ((dyadicChart b.n).open_source.preimage continuous_snd)
    have hmem : (a, b) ∈ {p : DyadicAff × DyadicAff | p.1.n = a.n ∧ p.2.n = b.n} := ⟨rfl, rfl⟩
    have hfst : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : DyadicAff × DyadicAff ↦ p.1.x) := by
      intro p
      have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (chartAt ℝ p.1) p.1 :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p.1)
          (mem_chart_source ℝ p.1)
      exact hc.comp p contMDiffAt_fst
    have hsnd : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : DyadicAff × DyadicAff ↦ p.2.x) := by
      intro p
      have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (chartAt ℝ p.2) p.2 :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p.2)
          (mem_chart_source ℝ p.2)
      exact hc.comp p contMDiffAt_snd
    let lin : ℝ × ℝ → ℝ := fun q ↦ q.1 + (2 : ℝ) ^ a.n * q.2
    have hlin : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ lin :=
      (contDiff_fst.add (contDiff_const.mul contDiff_snd)).contMDiff
    let cOut := chartAt ℝ (⟨a.n + b.n, 0⟩ : DyadicAff)
    have hsymm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ cOut.symm Set.univ :=
      contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (⟨a.n + b.n, 0⟩ : DyadicAff))
    have hcomp : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : DyadicAff × DyadicAff ↦ cOut.symm (lin (p.1.x, p.2.x))) :=
      hsymm.comp_contMDiff (hlin.comp (hfst.prodMk_space hsnd)) fun _ ↦ trivial
    refine hcomp.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact DyadicAff.ext (by change p.1.n + p.2.n = a.n + b.n; rw [hp.1, hp.2])
      (by change p.1.x + (2 : ℝ) ^ p.1.n * p.2.x = p.1.x + (2 : ℝ) ^ a.n * p.2.x; rw [hp.1])
  contMDiff_inv := by
    intro a
    have hchart : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (chartAt ℝ a) a :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) (mem_chart_source ℝ a)
    let lin : ℝ → ℝ := fun u ↦ -((2 : ℝ) ^ (-a.n) * u)
    have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ lin := (contDiff_const.mul contDiff_id).neg.contMDiff
    let cOut := chartAt ℝ (⟨-a.n, 0⟩ : DyadicAff)
    have hsymm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ cOut.symm :=
      (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (⟨-a.n, 0⟩ : DyadicAff))).comp_contMDiff
        contMDiff_id fun _ ↦ trivial
    refine ((hsymm.comp hlin).contMDiffAt.comp a hchart).congr_of_eventuallyEq ?_
    filter_upwards [(dyadicChart a.n).open_source.mem_nhds (rfl : a.n = a.n)] with b hb
    have hb' : b.n = a.n := hb
    exact DyadicAff.ext (by change -b.n = -a.n; rw [hb'])
      (by change -((2 : ℝ) ^ (-b.n) * b.x) = -((2 : ℝ) ^ (-a.n) * b.x); rw [hb'])

/-- **Sharpness of `[Finite (ConnectedComponents G)]`**: there exists a smooth 1-dimensional real
Lie group `G` (the dyadic affine group `ℝ ⋊₂ ℤ`) with infinitely many connected components whose
Lie algebra `LeftInvariantDerivation 𝓘(ℝ, ℝ) G` is abelian hence compact, yet admits **no**
positive- or negative-definite `Ad`-invariant bilinear form. -/
theorem exists_infinite_components_not_exists_definite_Ad_invariant :
    ∃ (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace ℝ G) (_ : Group G)
      (_ : LieGroup 𝓘(ℝ, ℝ) ∞ G),
      Infinite (ConnectedComponents G) ∧
      LieAlgebra.IsCompact (LeftInvariantDerivation 𝓘(ℝ, ℝ) G) ∧
      ¬ ∃ B : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, ℝ) G),
        ((∀ x, x ≠ 0 → 0 < B x x) ∨ (∀ x, x ≠ 0 → B x x < 0)) ∧
        ∀ (g : G) (x y : LeftInvariantDerivation 𝓘(ℝ, ℝ) G),
          B (Ad (I := 𝓘(ℝ, ℝ)) g x) (Ad (I := 𝓘(ℝ, ℝ)) g y) = B x y := by
  refine ⟨DyadicAff, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · have hn_cont : Continuous (fun a : DyadicAff ↦ a.n) :=
      continuous_fst.comp dyadicPairHomeomorph.continuous
    refine Infinite.of_injective (fun k : ℤ ↦ ConnectedComponents.mk (⟨k, 0⟩ : DyadicAff)) ?_
    intro k l hkl
    have hmem : (⟨l, 0⟩ : DyadicAff) ∈ connectedComponent (⟨k, 0⟩ : DyadicAff) := by
      rw [ConnectedComponents.coe_eq_coe.mp hkl]; exact mem_connectedComponent
    have himg := hn_cont.mapsTo_connectedComponent ⟨k, 0⟩ hmem
    rw [connectedComponent_eq_singleton, mem_singleton_iff] at himg
    exact himg.symm
  · let _ : T2Space DyadicAff := (𝓘(ℝ, ℝ)).t2Space_of_lieGroup ∞
    have hfd : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, ℝ) DyadicAff) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    have hfin1 : Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, ℝ) DyadicAff) = 1 := by
      rw [finrank_leftInvariantDerivation_eq_modelVectorSpace BoundarylessManifold.isInteriorPoint,
        Module.finrank_self ℝ]
    let b := Module.finBasisOfFinrankEq ℝ (LeftInvariantDerivation 𝓘(ℝ, ℝ) DyadicAff) hfin1
    have hab : ∀ x y : LeftInvariantDerivation 𝓘(ℝ, ℝ) DyadicAff, ⁅x, y⁆ = 0 := fun x y ↦ by
      have hx : x = b.repr x 0 • b 0 := by conv_lhs => rw [← b.sum_repr x]; simp
      have hy : y = b.repr y 0 • b 0 := by conv_lhs => rw [← b.sum_repr y]; simp
      rw [hx, hy, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    let Bip : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, ℝ) DyadicAff) :=
      LinearMap.mk₂ ℝ (fun x y ↦ b.repr x 0 * b.repr y 0)
        (fun _ _ _ ↦ by simp [add_mul])
        (fun _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add])
        (fun _ _ _ ↦ by simp [mul_left_comm])
    have hBsymm : Bip.IsSymm := ⟨fun x y ↦ mul_comm (b.repr x 0) (b.repr y 0)⟩
    have hBpos : Bip.toQuadraticMap.PosDef := by
      rw [Bip.posDef_toQuadraticMap_iff]
      intro x hx
      have h0 : b.repr x 0 ≠ 0 := fun h0 ↦ hx (by
        conv_lhs => rw [← b.sum_repr x]
        simp [h0])
      exact mul_self_pos.mpr h0
    have hBinv : Bip.lieInvariant (LeftInvariantDerivation 𝓘(ℝ, ℝ) DyadicAff) := fun x y z ↦ by
      rw [hab, hab, map_zero, LinearMap.zero_apply, map_zero, neg_zero]
    exact ⟨hfd, Bip, hBsymm, hBpos, hBinv⟩
  · rintro ⟨B, hdef, hAd⟩
    let _ : T2Space DyadicAff := (𝓘(ℝ, ℝ)).t2Space_of_lieGroup ∞
    have _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, ℝ) DyadicAff) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let g₀ : DyadicAff := ⟨1, 0⟩
    have hwritten : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (1 : DyadicAff)
        (conjDiffeomorph (I := 𝓘(ℝ, ℝ)) (n := 1) g₀) = fun u : ℝ ↦ (2 : ℝ) * u := by
      funext u
      have hval : conjDiffeomorph (I := 𝓘(ℝ, ℝ)) (n := 1) g₀ ⟨0, u⟩ = ⟨0, 2 * u⟩ := by
        rw [conjDiffeomorph_apply]
        ext
        · change (1 : ℤ) + 0 + -1 = 0; omega
        · change (0 : ℝ) + (2 : ℝ) ^ (1 : ℤ) * u +
            (2 : ℝ) ^ ((1 : ℤ) + 0) * -((2 : ℝ) ^ (-(1 : ℤ)) * 0) = 2 * u
          norm_num
      change extChartAt 𝓘(ℝ, ℝ) (conjDiffeomorph (I := 𝓘(ℝ, ℝ)) (n := 1) g₀ 1)
        (conjDiffeomorph (I := 𝓘(ℝ, ℝ)) (n := 1) g₀
          ((extChartAt 𝓘(ℝ, ℝ) (1 : DyadicAff)).symm u)) = 2 * u
      have h1 : conjDiffeomorph (I := 𝓘(ℝ, ℝ)) (n := 1) g₀ 1 = 1 := by simp
      rw [h1]
      change (dyadicChart 0) (conjDiffeomorph (I := 𝓘(ℝ, ℝ)) (n := 1) g₀ ⟨0, u⟩) = 2 * u
      rw [hval]; rfl
    have hmf : ∀ v : GroupLieAlgebra 𝓘(ℝ, ℝ) DyadicAff,
        tangentAd (I := 𝓘(ℝ, ℝ)) g₀ v = (2 : ℝ) • v := fun v ↦ by
      rw [tangentAd_apply, adjointContinuousLinearMap_apply]
      have hmd := (conjDiffeomorph (I := 𝓘(ℝ, ℝ)) (n := 1) g₀).mdifferentiable one_ne_zero 1
      rw [hmd.mfderiv, hwritten, ModelWithCorners.range_eq_univ, fderivWithin_univ]
      have hfd2 : fderiv ℝ (fun u : ℝ ↦ (2 : ℝ) * u)
          (extChartAt 𝓘(ℝ, ℝ) (1 : DyadicAff) 1) = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
        simpa using (((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt).const_mul (2 : ℝ)).fderiv
      have h1 : conjDiffeomorph (I := 𝓘(ℝ, ℝ)) (n := 1) g₀ 1 = 1 := by simp
      have hcast : ∀ (y : DyadicAff) (_ : y = 1) (u : ℝ),
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ) y).symm u : GroupLieAlgebra 𝓘(ℝ, ℝ) DyadicAff) =
            (tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : DyadicAff)).symm u := by
        rintro _ rfl _; rfl
      rw [hfd2]
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
      exact congrArg ((2 : ℝ) • ·) ((hcast _ h1 _).trans
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : DyadicAff)).symm_apply_apply v))
    have hAd_two : ∀ X : LeftInvariantDerivation 𝓘(ℝ, ℝ) DyadicAff,
        Ad (I := 𝓘(ℝ, ℝ)) g₀ X = (2 : ℝ) • X := fun X ↦ by
      let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, ℝ)) (G := DyadicAff)
        BoundarylessManifold.isInteriorPoint
      apply e.injective
      rw [map_smul]
      exact (leftInvariantDerivationLieEquivGroupLieAlgebra_Ad g₀ X).trans (hmf (e X))
    have hfin1 : Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, ℝ) DyadicAff) = 1 := by
      rw [finrank_leftInvariantDerivation_eq_modelVectorSpace BoundarylessManifold.isInteriorPoint,
        Module.finrank_self ℝ]
    let b := Module.finBasisOfFinrankEq ℝ (LeftInvariantDerivation 𝓘(ℝ, ℝ) DyadicAff) hfin1
    let X₀ := b 0
    have hX₀ : X₀ ≠ 0 := b.ne_zero 0
    have hB0 : B X₀ X₀ = 0 := by
      have heq := hAd g₀ X₀ X₀
      simp only [hAd_two, map_smul, LinearMap.smul_apply, smul_eq_mul] at heq
      linarith
    rcases hdef with hpos | hneg
    · exact (hpos X₀ hX₀).ne' hB0
    · exact (hneg X₀ hX₀).ne hB0

end DyadicAffineWitness

end Witnesses

end LieGroup

end
