/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.ComplexGroup.MaximalCompactSplitting
public import PaperLib.Geometry.Lie.ComplexGroup.SubgroupQuotient
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.LocallyCompactGroupLie.SolvableRadical

import Mathlib.Topology.Homotopy.Lifting
import PaperLib.Geometry.Lie.IdealSubgroup
import PaperLib.Geometry.Lie.IntegralLeaf.IdealClosure
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
import PaperLib.Topology.TopologicalGroup.MalcevIwasawaStructure
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.UniversalCover
import TauCeti.Geometry.Manifold.Topology

/-!
# Closedness of Integral Subgroups Containing a Maximal Compact Subgroup

This module proves the Hilgert–Neeb closedness theorem for connected integral subgroups containing
a maximal compact subgroup (`PaperLib.LieGroup.isClosed_closure_lieExp_of_lieSubalgebra_le`) and
deduces Corollary 14.5.6 for complex Lie groups
(`PaperLib.ComplexLieGroup.isComplexLieSubgroup_complexSpanIntegralSubgroup`): for any connected
finite-dimensional complex analytic Lie group `G` and maximal compact subgroup `K ≤ G`, the
integral subgroup `K* = complexSpanIntegralSubgroup E G K` is a closed complex Lie subgroup whose
complex Lie subalgebra has underlying `ℂ`-submodule `(complexSpanLieSubalgebra E G K).toSubmodule`.

## Proof outline

Let `G` be a finite-dimensional connected Hausdorff real Lie group, `S` a Lie subalgebra of
`LeftInvariantDerivation 𝓘(ℝ, E) G`, `H = Subgroup.closure (lieExp '' S)`, and `K ≤ G` a maximal
compact subgroup with `Lie(K) ≤ S`:

1. **Closure and normality at the Lie algebra level**: `L = H.topologicalClosure` is a closed
   connected embedded Lie subgroup of `G` containing `K` (so `K_L = K.subgroupOf L` is maximal
   compact in `L`). Since `Ad(H)` preserves the closed finite-dimensional subspace `S`, continuity
   of `Ad` shows `Ad(L)` preserves `S`, hence `S_L = S.comap dL.lieMapSubtypeVal` is a Lie ideal
   of `Lie(L)`.
2. **Universal cover and ideal closedness**: lifting `S_L` along the universal covering projection
   `p : L̃ → L` (`TauCeti.UniversalCover (1 : L)`) yields a Lie ideal `S̃ ◁ Lie(L̃)` whose integral
   subgroup `H̃ = Subgroup.closure (lieExp '' S̃)` is closed and simply connected in `L̃` by
   `PaperLib.LieGroup.isClosed_and_simplyConnected_closure_lieExp_lieIdeal`.
3. **Kernel containment via Malcev–Iwasawa**: for `d ∈ ker p`, a path `α` in `L̃` from `1` to `d`
   projects to a loop `p ∘ α` at `1` in `L`. By the Malcev–Iwasawa Euclidean splitting
   `K_L × ℝ^m ≃ₜ L`, `p ∘ α` is homotopic rel endpoints to a loop `β` in `K_L`. Lifting `β` along
   `p` starting at `1` gives a path `β̃` inside `P = p⁻¹(K_L)` ending at `d` by homotopy lifting.
   Because `Lie(P) ≤ S̃ ≤ Lie(H̃)`, `H̃.subgroupOf P` is clopen in `P`, forcing `d = β̃(1) ∈ H̃`.
4. **Descent to `L` and `G`**: since `ker p ≤ H̃`, `p⁻¹(p '' H̃) = H̃` is closed in `L̃`; because
   `p` is an open surjection, `H.subgroupOf L = p '' H̃` is closed in `L`, hence `H` is closed in
   `G`. Applying `PaperLib.LieGroup.lieSubalgebraOfSubgroup_closure_lieExp_eq_of_isClosed` then
   identifies `Lie(K*) = S`, proving `IsComplexLieSubgroup E K*` and the complex Lie subalgebra
   identity.

## Main results

* `PaperLib.LieGroup.isClosed_closure_lieExp_of_lieSubalgebra_le`
* `PaperLib.ComplexLieGroup.isComplexLieSubgroup_complexSpanIntegralSubgroup`

## References

* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
  Mathematics, Springer, New York, 2012, Theorem 14.5.3 & Corollary 14.5.6, pp. 554–556,
  DOI: `10.1007/978-0-387-84794-8`.
* Oleg Aristov, *The structure of the linearizer of a connected complex Lie group*,
  arXiv:2203.04145 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TauCeti.Lie
open scoped ContDiff Manifold

noncomputable section

namespace PaperLib.LieGroup

section RealClosedness

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private lemma Ad_mem_of_mem_closure_lieExp
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
    (S : LieSubalgebra ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))
    {g : G}
    (hg : g ∈ Subgroup.closure
      (lieExp (I := 𝓘(ℝ, E)) '' (S : Set (LeftInvariantDerivation 𝓘(ℝ, E) G))))
    {X : LeftInvariantDerivation 𝓘(ℝ, E) G} (hX : X ∈ S) :
    Ad (I := 𝓘(ℝ, E)) g X ∈ S := by
  let V := LeftInvariantDerivation 𝓘(ℝ, E) G
  have _ : FiniteDimensional ℝ V :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let H_stab : Subgroup G :=
    { carrier := {h : G | ∀ Z ∈ S, Ad (I := 𝓘(ℝ, E)) h Z ∈ S}
      one_mem' := fun Z hZ ↦ by
        rw [map_one, LieEquiv.one_eq_refl, LieEquiv.refl_apply]
        exact hZ
      mul_mem' := fun {a b} ha hb Z hZ ↦ by
        rw [map_mul, LieEquiv.mul_eq_trans, LieEquiv.trans_apply]
        exact ha _ (hb Z hZ)
      inv_mem' := fun {a} ha Z hZ ↦ by
        let f : S.toSubmodule →ₗ[ℝ] S.toSubmodule :=
          { toFun := fun x ↦ ⟨Ad (I := 𝓘(ℝ, E)) a x.val, ha x.val x.property⟩
            map_add' := fun x y ↦ Subtype.ext ((Ad (I := 𝓘(ℝ, E)) a).map_add x.val y.val)
            map_smul' := fun r x ↦ Subtype.ext ((Ad (I := 𝓘(ℝ, E)) a).map_smul r x.val) }
        have hf_inj : Function.Injective f := fun x y hxy ↦
          Subtype.ext ((Ad (I := 𝓘(ℝ, E)) a).injective (congrArg Subtype.val hxy))
        have hf_surj : Function.Surjective f := LinearMap.surjective_of_injective hf_inj
        obtain ⟨y, hy⟩ := hf_surj ⟨Z, hZ⟩
        have hy' : Ad (I := 𝓘(ℝ, E)) a y.val = Z := congrArg Subtype.val hy
        rw [map_inv, LieEquiv.inv_eq_symm, ← hy', LieEquiv.symm_apply_apply]
        exact y.property }
  have hle : Subgroup.closure
      (lieExp (I := 𝓘(ℝ, E)) '' (S : Set (LeftInvariantDerivation 𝓘(ℝ, E) G))) ≤ H_stab := by
    rw [Subgroup.closure_le]
    rintro _ ⟨Y, hY, rfl⟩ Z hZ
    exact Ad_lieExp_mem_of_forall_lie_mem (S := S.toSubmodule) (fun _ hZ' ↦ S.lie_mem hY hZ') hZ
  exact hle hg X hX

private lemma Ad_mem_of_mem_topologicalClosure_closure_lieExp
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [IsTopologicalGroup G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
    (S : LieSubalgebra ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))
    {g : G}
    (hg : g ∈ (Subgroup.closure
      (lieExp (I := 𝓘(ℝ, E)) '' (S : Set (LeftInvariantDerivation 𝓘(ℝ, E) G)))).topologicalClosure)
    {X : LeftInvariantDerivation 𝓘(ℝ, E) G} (hX : X ∈ S) :
    Ad (I := 𝓘(ℝ, E)) g X ∈ S := by
  let V := LeftInvariantDerivation 𝓘(ℝ, E) G
  have _ : FiniteDimensional ℝ V :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let H : Subgroup G :=
    Subgroup.closure (lieExp (I := 𝓘(ℝ, E)) '' (S : Set V))
  have hcont : Continuous (fun h : G ↦ Ad (I := 𝓘(ℝ, E)) h X) :=
    (contMDiff_Ad_apply (I := 𝓘(ℝ, E)) (G := G)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hS_closed : IsClosed (S.toSubmodule : Set V) :=
    Submodule.isClosed_of_finiteDimensional S.toSubmodule
  have hsub : (H : Set G) ⊆ (fun h : G ↦ Ad (I := 𝓘(ℝ, E)) h X) ⁻¹' (S.toSubmodule : Set V) :=
    fun h hh ↦ Ad_mem_of_mem_closure_lieExp S hh hX
  have hcl : closure (H : Set G) ⊆
      (fun h : G ↦ Ad (I := 𝓘(ℝ, E)) h X) ⁻¹' (S.toSubmodule : Set V) :=
    closure_minimal hsub (hS_closed.preimage hcont)
  have hg' : g ∈ closure (H : Set G) := (Subgroup.topologicalClosure_coe (s := H)) ▸ hg
  exact hcl hg'

private lemma isPreconnected_closure_lieExp
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
    (S : LieSubalgebra ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)) :
    IsPreconnected
      ((Subgroup.closure
        (lieExp (I := 𝓘(ℝ, E)) '' (S : Set (LeftInvariantDerivation 𝓘(ℝ, E) G))) : Subgroup G) :
          Set G) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let N : Subgroup G :=
    Subgroup.closure (lieExp (I := 𝓘(ℝ, E)) '' (S : Set (LeftInvariantDerivation 𝓘(ℝ, E) G)))
  have hjoin : ∀ g : N, Joined (1 : N) g := by
    rintro ⟨g, hg⟩
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨X, hX, rfl⟩
      refine ⟨{ toFun := fun t : unitInterval ↦
                  ⟨lieExp (I := 𝓘(ℝ, E)) ((t : ℝ) • X),
                    Subgroup.subset_closure ⟨(t : ℝ) • X, S.smul_mem (t : ℝ) hX, rfl⟩⟩
                continuous_toFun := Continuous.subtype_mk
                  ((contMDiff_lieExp (I := 𝓘(ℝ, E)) (G := G)).continuous.comp
                    (continuous_subtypeVal.smul continuous_const)) _
                source' := Subtype.ext (by simp [lieExp_zero])
                target' := Subtype.ext (by simp) }⟩
    | one => exact Joined.refl 1
    | mul a b ha hb iha ihb =>
      obtain ⟨p⟩ := iha
      obtain ⟨q⟩ := ihb
      refine ⟨{ toFun := fun t ↦ p t * q t
                continuous_toFun := p.continuous.mul q.continuous
                source' := by simp
                target' := Subtype.ext (congrArg₂ (· * ·)
                  (congrArg Subtype.val p.target) (congrArg Subtype.val q.target)) }⟩
    | inv a ha iha =>
      obtain ⟨p⟩ := iha
      refine ⟨{ toFun := fun t ↦ (p t)⁻¹
                continuous_toFun := p.continuous.inv
                source' := by simp
                target' := Subtype.ext (congrArg Inv.inv (congrArg Subtype.val p.target)) }⟩
  have _ : PathConnectedSpace N := ⟨⟨1⟩, fun x y ↦ (hjoin x).symm.trans (hjoin y)⟩
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

private lemma lie_mem_of_mem_lieSubalgebraOfSubgroup_topologicalClosure
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [IsTopologicalGroup G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
    (S : LieSubalgebra ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))
    {Y X : LeftInvariantDerivation 𝓘(ℝ, E) G}
    (hY : Y ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E))
      (Subgroup.closure
        (lieExp (I := 𝓘(ℝ, E)) ''
          (S : Set (LeftInvariantDerivation 𝓘(ℝ, E) G)))).topologicalClosure)
    (hX : X ∈ S) :
    ⁅Y, X⁆ ∈ S :=
  lie_mem_of_forall_Ad_lieExp_smul_mem (S := S.toSubmodule) fun s ↦
    Ad_mem_of_mem_topologicalClosure_closure_lieExp S
      (lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup (Subgroup.isClosed_topologicalClosure _) hY s)
      hX

private lemma isMaximalCompact_subgroupOf_of_le
    {G : Type*} [Group G] [TopologicalSpace G] {K L : Subgroup G}
    (hK : K.IsMaximalCompact) (hKL : K ≤ L) :
    (K.subgroupOf L).IsMaximalCompact := by
  rw [Subgroup.isMaximalCompact_iff]
  refine ⟨?_, fun M hM_comp hle ↦ ?_⟩
  · have hcoe : (Subtype.val : L → G) '' ((K.subgroupOf L : Subgroup L) : Set L) = (K : Set G) := by
      ext g
      constructor
      · rintro ⟨⟨x, _⟩, hx, rfl⟩
        exact hx
      · intro hg
        exact ⟨⟨g, hKL hg⟩, hg, rfl⟩
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    exact hcoe.symm ▸ hK.isCompact
  · have hM_map_comp : IsCompact ((M.map L.subtype : Subgroup G) : Set G) := by
      rw [Subgroup.coe_map]
      exact hM_comp.image continuous_subtypeVal
    have hK_le_map : K ≤ M.map L.subtype := fun g hg ↦
      ⟨⟨g, hKL hg⟩, hle hg, rfl⟩
    have heq : K = M.map L.subtype :=
      (Subgroup.isMaximalCompact_iff.mp hK).2 _ hM_map_comp hK_le_map
    apply le_antisymm hle
    intro x hx
    have hxK : (x : G) ∈ K := by
      rw [heq]
      exact ⟨x, hx, rfl⟩
    exact hxK

/-- **Hilgert–Neeb closedness theorem for integral subgroups containing a maximal compact
subgroup** (J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer, 2012,
Theorem 14.5.3, p. 554): in a finite-dimensional connected Hausdorff real Lie group `G`, if `S` is
a Lie subalgebra containing the Lie algebra of a maximal compact subgroup `K ≤ G` with `K ≤ H`,
where `H = Subgroup.closure (lieExp '' S)`, then `H` is closed in `G`. -/
@[megatheorem_corollary]
theorem isClosed_closure_lieExp_of_lieSubalgebra_le
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
    (S : LieSubalgebra ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))
    {K : Subgroup G} (hK : K.IsMaximalCompact)
    (hKLie : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K ≤ S)
    (hKH : K ≤ Subgroup.closure
      (lieExp (I := 𝓘(ℝ, E)) '' (S : Set (LeftInvariantDerivation 𝓘(ℝ, E) G)))) :
    IsClosed
      ((Subgroup.closure
        (lieExp (I := 𝓘(ℝ, E)) '' (S : Set (LeftInvariantDerivation 𝓘(ℝ, E) G))) : Subgroup G) :
          Set G) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) G
  have _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let H : Subgroup G := Subgroup.closure (lieExp (I := 𝓘(ℝ, E)) '' (S : Set 𝔤))
  let L : Subgroup G := H.topologicalClosure
  have hL_closed : IsClosed (L : Set G) := H.isClosed_topologicalClosure
  have hH_le_L : H ≤ L := Subgroup.le_topologicalClosure H
  have hK_le_L : K ≤ L := hKH.trans hH_le_L
  have hL_preconn : IsPreconnected (L : Set G) := by
    rw [Subgroup.topologicalClosure_coe]
    exact (isPreconnected_closure_lieExp S).closure
  have _ : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hL_preconn
  have _ : ConnectedSpace L := ⟨⟨1⟩⟩
  -- Embedded Lie subgroup structure on `L`.
  let dL := EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, E)) hL_closed
  let EL := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) L).toSubmodule
  let _ : ChartedSpace EL L := dL.chartedSpace
  let _ : LieGroup 𝓘(ℝ, EL) ∞ L := dL.lieGroup
  have _ : FiniteDimensional ℝ EL := inferInstance
  let 𝔩 := LeftInvariantDerivation 𝓘(ℝ, EL) L
  have _ : FiniteDimensional ℝ 𝔩 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hS_le_lieL : S ≤ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) L := fun X hX ↦ by
    rw [mem_lieSubalgebraOfSubgroup hL_closed]
    intro t
    exact hH_le_L (Subgroup.subset_closure ⟨t • X, S.smul_mem t hX, rfl⟩)
  -- `S` pulls back to a Lie ideal `SL` of `𝔩`.
  let SL : LieIdeal ℝ 𝔩 :=
    { carrier := {X : 𝔩 | dL.lieMapSubtypeVal X ∈ S}
      add_mem' := fun {X Y} hX hY ↦ by
        change dL.lieMapSubtypeVal (X + Y) ∈ S
        rw [map_add]
        exact S.add_mem hX hY
      zero_mem' := by
        change dL.lieMapSubtypeVal 0 ∈ S
        rw [map_zero]
        exact S.zero_mem
      smul_mem' := fun r {X} hX ↦ by
        change dL.lieMapSubtypeVal (r • X) ∈ S
        rw [map_smul]
        exact S.smul_mem r hX
      lie_mem := fun {Y X} hX ↦ by
        change dL.lieMapSubtypeVal ⁅Y, X⁆ ∈ S
        rw [LieHom.map_lie]
        exact lie_mem_of_mem_lieSubalgebraOfSubgroup_topologicalClosure S
          (dL.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup Y) hX }
  -- Universal covering Lie group `L̃ → L`.
  let _ : LocallyPathConnectedSpace L := 𝓘(ℝ, EL).locallyPathConnectedSpace_of_chartedSpace L
  let _ : TauCeti.SemilocallySimplyConnectedSpace L := 𝓘(ℝ, EL).semilocallySimplyConnectedSpace L
  have _ : PathConnectedSpace L :=
    pathConnectedSpace_iff_univ.mpr
      ((isOpen_univ (X := L)).isConnected_iff_isPathConnected.mp isConnected_univ)
  let Ltilde := TauCeti.UniversalCover (1 : L)
  let _ : T2Space Ltilde := 𝓘(ℝ, EL).t2Space_of_lieGroup ∞
  have _ : SimplyConnectedSpace Ltilde := TauCeti.UniversalCover.simplyConnectedSpace (1 : L)
  let pCont : Ltilde →ₜ* L := TauCeti.UniversalCover.projHom
  let pSmooth : ContMDiffMonoidMorphism 𝓘(ℝ, EL) 𝓘(ℝ, EL) ∞ Ltilde L :=
    pCont.toContMDiffMonoidMorphism 𝓘(ℝ, EL) 𝓘(ℝ, EL)
  have hpSmooth_apply : ∀ x : Ltilde, pSmooth x = pCont x := fun x ↦
    congrFun (ContinuousMonoidHom.coe_toContMDiffMonoidMorphism
      (I := 𝓘(ℝ, EL)) (I' := 𝓘(ℝ, EL)) pCont) x
  have hp_cov : IsCoveringMap (pCont : Ltilde → L) := TauCeti.UniversalCover.isCoveringMap_projHom
  let eProj : LeftInvariantDerivation 𝓘(ℝ, EL) Ltilde ≃ₗ⁅ℝ⁆ 𝔩 :=
    TauCeti.UniversalCover.lieEquivProjHom 𝓘(ℝ, EL) L
  let Stilde : LieIdeal ℝ (LeftInvariantDerivation 𝓘(ℝ, EL) Ltilde) := SL.comap eProj.toLieHom
  let Htilde : Subgroup Ltilde :=
    Subgroup.closure
      (lieExp (I := 𝓘(ℝ, EL)) '' (Stilde : Set (LeftInvariantDerivation 𝓘(ℝ, EL) Ltilde)))
  -- Apply Target 1 on the simply connected covering group `L̃`.
  have hHtilde_closed : IsClosed (Htilde : Set Ltilde) :=
    (isClosed_and_simplyConnected_closure_lieExp_lieIdeal (I := 𝓘(ℝ, EL)) Ltilde Stilde).1
  -- Identify `p '' H̃ = H.subgroupOf L`.
  have hmap_Htilde : Htilde.map pCont.toMonoidHom = H.subgroupOf L := by
    have hHL_eq : H.subgroupOf L =
        Subgroup.closure (lieExp (I := 𝓘(ℝ, EL)) '' (SL : Set 𝔩)) := by
      apply Subgroup.map_injective L.subtype_injective
      have hleft : (H.subgroupOf L).map L.subtype = H :=
        Subgroup.map_subgroupOf_eq_of_le hH_le_L
      rw [hleft, MonoidHom.map_closure]
      change Subgroup.closure (lieExp (I := 𝓘(ℝ, E)) '' (S : Set 𝔤)) =
        Subgroup.closure (L.subtype '' (lieExp (I := 𝓘(ℝ, EL)) '' (SL : Set 𝔩)))
      congr 1
      ext g
      constructor
      · rintro ⟨Y, hY, rfl⟩
        have hY_range : Y ∈ dL.lieMapSubtypeVal.range := by
          rw [dL.range_lieMapSubtypeVal_eq]
          exact hS_le_lieL hY
        obtain ⟨X, rfl⟩ := hY_range
        refine ⟨lieExp (I := 𝓘(ℝ, EL)) X, ⟨X, hY, rfl⟩, ?_⟩
        have h1 := map_lieExp dL.subtypeVal X
        dsimp only at h1
        rw [← dL.lieMapSubtypeVal_apply, dL.subtypeVal_apply] at h1
        exact h1
      · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
        refine ⟨dL.lieMapSubtypeVal X, hX, ?_⟩
        have h1 := map_lieExp dL.subtypeVal X
        dsimp only at h1
        rw [← dL.lieMapSubtypeVal_apply, dL.subtypeVal_apply] at h1
        exact h1.symm
    rw [hHL_eq, MonoidHom.map_closure]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      refine ⟨eProj X, hX, ?_⟩
      have h1 := map_lieExp pSmooth X
      dsimp only at h1
      rw [hpSmooth_apply, ← TauCeti.UniversalCover.lieEquivProjHom_apply] at h1
      exact h1.symm
    · rintro ⟨Y, hY, rfl⟩
      refine ⟨lieExp (I := 𝓘(ℝ, EL)) (eProj.symm Y), ⟨eProj.symm Y, ?_, rfl⟩, ?_⟩
      · change eProj (eProj.symm Y) ∈ SL
        simpa using hY
      · have h1 := map_lieExp pSmooth (eProj.symm Y)
        dsimp only at h1
        rw [hpSmooth_apply, ← TauCeti.UniversalCover.lieEquivProjHom_apply,
          LieEquiv.apply_symm_apply] at h1
        exact h1
  -- Show `ker p ≤ H̃` using Malcev–Iwasawa on `(L, K_L)`.
  let KL : Subgroup L := K.subgroupOf L
  have hKL_max : KL.IsMaximalCompact := isMaximalCompact_subgroupOf_of_le hK hK_le_L
  have hKL_closed : IsClosed (KL : Set L) := hKL_max.isCompact.isClosed
  let P : Subgroup Ltilde := KL.comap pCont.toMonoidHom
  have hP_closed : IsClosed (P : Set Ltilde) := hKL_closed.preimage pCont.continuous
  have hlieP_le : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EL)) P ≤
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EL)) Htilde := by
    intro X hX
    have hX_Stilde : X ∈ Stilde := by
      change dL.lieMapSubtypeVal (eProj X) ∈ S
      apply hKLie
      rw [mem_lieSubalgebraOfSubgroup hK.isCompact.isClosed]
      intro t
      have hmemP : lieExp (I := 𝓘(ℝ, EL)) (t • X) ∈ P :=
        lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hP_closed hX t
      have hp_exp : pCont (lieExp (I := 𝓘(ℝ, EL)) (t • X)) =
          lieExp (I := 𝓘(ℝ, EL)) (t • eProj X) := by
        have h1 := map_lieExp pSmooth (t • X)
        dsimp only at h1
        rw [hpSmooth_apply, map_smul, ← TauCeti.UniversalCover.lieEquivProjHom_apply] at h1
        exact h1
      have hmemKL : lieExp (I := 𝓘(ℝ, EL)) (t • eProj X) ∈ KL := hp_exp ▸ hmemP
      have hdL_exp : ((lieExp (I := 𝓘(ℝ, EL)) (t • eProj X) : L) : G) =
          lieExp (I := 𝓘(ℝ, E)) (t • dL.lieMapSubtypeVal (eProj X)) := by
        have h1 := map_lieExp dL.subtypeVal (t • eProj X)
        dsimp only at h1
        rw [map_smul, ← dL.lieMapSubtypeVal_apply, dL.subtypeVal_apply] at h1
        exact h1
      rw [← hdL_exp]
      exact hmemKL
    rw [mem_lieSubalgebraOfSubgroup hHtilde_closed]
    intro t
    exact Subgroup.subset_closure ⟨t • X, Stilde.smul_mem t hX_Stilde, rfl⟩
  have hHP_open : IsOpen (Htilde.subgroupOf P : Set P) :=
    isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le (I := 𝓘(ℝ, EL)) hHtilde_closed hP_closed
      hlieP_le
  have hHP_clopen : IsClopen (Htilde.subgroupOf P : Set P) :=
    ⟨(Htilde.subgroupOf P).isClosed_of_isOpen hHP_open, hHP_open⟩
  have hL_lie : _root_.TopologicalGroup.IsFiniteDimRealLieGroup L :=
    _root_.TopologicalGroup.isFiniteDimRealLieGroup_of_lieGroup (E := EL) (G := L)
  obtain ⟨KL', hKL_le', hKL'_max, eSplit, he0⟩ :=
    PaperLib.TopologicalGroup.exists_maxCompact_prod_euclidean_fixing_subgroup hL_lie
      hKL_max.isCompact
  have hKL'_eq : KL' = KL :=
    ((Subgroup.isMaximalCompact_iff.mp hKL_max).2 KL' hKL'_max.isCompact hKL_le').symm
  subst hKL'_eq
  have hker_le_Htilde : pCont.toMonoidHom.ker ≤ Htilde := by
    intro d hd
    have hpd : pCont d = 1 := hd
    let α : Path (1 : Ltilde) d := (PathConnectedSpace.joined (1 : Ltilde) d).somePath
    let γ : Path (1 : L) 1 := (α.map pCont.continuous).cast pCont.map_one.symm hpd.symm
    have he1 : eSplit.symm (1 : L) = ((1 : KL), 0) :=
      eSplit.symm_apply_eq.mpr (he0 1).symm
    let β : Path (1 : KL) 1 :=
      { toFun := fun t ↦ (eSplit.symm (γ t)).1
        continuous_toFun := continuous_fst.comp (eSplit.symm.continuous.comp γ.continuous)
        source' := by simp [γ.source, he1]
        target' := by simp [γ.target, he1] }
    let βL : Path (1 : L) 1 := β.map continuous_subtypeVal
    have hhom : Path.Homotopic βL γ := by
      let f : unitInterval × unitInterval → KL × _ := fun p ↦ eSplit.symm (γ p.2)
      have hf : Continuous f := eSplit.symm.continuous.comp (γ.continuous.comp continuous_snd)
      refine ⟨{ toFun := fun p ↦ eSplit ((f p).1, (p.1 : ℝ) • (f p).2)
                continuous_toFun := eSplit.continuous.comp (Continuous.prodMk
                  (continuous_fst.comp hf)
                  (Continuous.smul (continuous_subtypeVal.comp continuous_fst)
                    (continuous_snd.comp hf)))
                map_zero_left := fun t ↦ by
                  simp only [f, Set.Icc.coe_zero, zero_smul]
                  exact he0 (eSplit.symm (γ t)).1
                map_one_left := fun t ↦ by
                  simp only [f, Set.Icc.coe_one, one_smul, Prod.mk.eta,
                    Homeomorph.apply_symm_apply]
                  rfl
                prop' := fun s t ht ↦ by
                  rcases ht with rfl | rfl
                  · simp [f, γ.source, he1, he0 1, βL, β]
                  · simp [f, γ.target, he1, he0 1, βL, β] }⟩
    have hlift_γ : hp_cov.liftPath γ.toContinuousMap 1 (by simp [γ.source]) =
        α.toContinuousMap := by
      symm
      rw [hp_cov.eq_liftPath_iff']
      refine ⟨funext fun t ↦ rfl, α.source⟩
    let βtilde : C(unitInterval, Ltilde) :=
      hp_cov.liftPath βL.toContinuousMap 1 (by simp [βL.source])
    have hβtilde_end : βtilde 1 = d := by
      have hend := hp_cov.liftPath_apply_one_eq_of_homotopicRel hhom 1
        (by simp [βL.source]) (by simp [γ.source])
      rw [hlift_γ] at hend
      exact hend.trans α.target
    have hβtilde_mem_P : ∀ t : unitInterval, βtilde t ∈ P := fun t ↦ by
      have hproj : pCont (βtilde t) = βL t :=
        congrFun (hp_cov.liftPath_lifts βL.toContinuousMap 1 (by simp [βL.source])) t
      change pCont (βtilde t) ∈ KL
      rw [hproj]
      exact (β t).property
    let γP : C(unitInterval, P) :=
      ⟨fun t ↦ ⟨βtilde t, hβtilde_mem_P t⟩, βtilde.continuous.subtype_mk hβtilde_mem_P⟩
    have hclopen_pre : IsClopen (γP ⁻¹' (Htilde.subgroupOf P : Set P)) :=
      hHP_clopen.preimage γP.continuous
    have h0_mem : (0 : unitInterval) ∈ γP ⁻¹' (Htilde.subgroupOf P : Set P) := by
      have h0 : βtilde 0 = 1 :=
        hp_cov.liftPath_zero βL.toContinuousMap 1 (by simp [βL.source])
      change βtilde 0 ∈ Htilde
      rw [h0]
      exact Htilde.one_mem
    have huniv : γP ⁻¹' (Htilde.subgroupOf P : Set P) = Set.univ :=
      hclopen_pre.eq_univ ⟨0, h0_mem⟩
    have h1_mem : (1 : unitInterval) ∈ γP ⁻¹' (Htilde.subgroupOf P : Set P) :=
      huniv ▸ Set.mem_univ 1
    rw [← hβtilde_end]
    exact h1_mem
  -- Since `ker p ≤ H̃`, `p⁻¹(H_L) = H̃` is closed, so `H_L` is closed in `L` and `H` in `G`.
  have hpre_eq : (pCont : Ltilde → L) ⁻¹' ((H.subgroupOf L : Subgroup L) : Set L) =
      (Htilde : Set Ltilde) := by
    ext x
    constructor
    · intro hx
      have hx' : pCont x ∈ Htilde.map pCont.toMonoidHom := hmap_Htilde.symm ▸ hx
      rcases hx' with ⟨y, hy, hyx⟩
      change pCont y = pCont x at hyx
      have hker : y⁻¹ * x ∈ pCont.toMonoidHom.ker := by
        change pCont (y⁻¹ * x) = 1
        rw [map_mul, map_inv, hyx, inv_mul_cancel]
      have hmul := Htilde.mul_mem hy (hker_le_Htilde hker)
      simpa using hmul
    · intro hx
      rw [← hmap_Htilde]
      exact ⟨x, hx, rfl⟩
  have hHL_closed : IsClosed ((H.subgroupOf L : Subgroup L) : Set L) := by
    have hsurj : Function.Surjective (pCont : Ltilde → L) := by
      change Function.Surjective ⇑(TauCeti.UniversalCover.projHom (G := L))
      rw [TauCeti.UniversalCover.coe_projHom (G := L)]
      exact TauCeti.UniversalCover.proj_surjective (x₀ := (1 : L))
    have hcompl : ((H.subgroupOf L : Subgroup L) : Set L)ᶜ =
        (pCont : Ltilde → L) '' (Htilde : Set Ltilde)ᶜ := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := hsurj y
        refine ⟨x, fun hx ↦ hy ?_, rfl⟩
        exact (Set.ext_iff.mp hpre_eq x).mpr hx
      · rintro ⟨x, hx, rfl⟩ hy
        exact hx ((Set.ext_iff.mp hpre_eq x).mp hy)
    rw [← isOpen_compl_iff, hcompl]
    exact hp_cov.isOpenMap _ hHtilde_closed.isOpen_compl
  have himg_H : Subtype.val '' ((H.subgroupOf L : Subgroup L) : Set L) = (H : Set G) := by
    ext g
    constructor
    · rintro ⟨⟨x, _⟩, hx, rfl⟩
      exact hx
    · intro hg
      exact ⟨⟨g, hH_le_L hg⟩, hg, rfl⟩
  rw [← himg_H]
  exact hL_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hHL_closed

end RealClosedness

end PaperLib.LieGroup

namespace PaperLib.ComplexLieGroup

open _root_.LieGroup

section ComplexSpanClosed

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Closedness and Lie subalgebra of `K*` for a maximal compact subgroup `K`** (J. Hilgert and
K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer, 2012, Corollary 14.5.6, p. 556): for
any connected finite-dimensional complex analytic Lie group `G` and maximal compact subgroup
`K ≤ G`, `complexSpanIntegralSubgroup E G K` is a closed complex Lie subgroup whose complex Lie
subalgebra has underlying `ℂ`-submodule `(complexSpanLieSubalgebra E G K).toSubmodule`. -/
@[megatheorem_corollary]
theorem isComplexLieSubgroup_complexSpanIntegralSubgroup {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] {K : Subgroup G}
    (hK : Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K) :
    ∃ hKstar : IsComplexLieSubgroup E (complexSpanIntegralSubgroup E G K),
      (complexLieSubalgebra E (complexSpanIntegralSubgroup E G K) hKstar).toSubmodule =
        (let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
         (complexSpanLieSubalgebra E G K).toSubmodule) := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  let r := realificationDerivationEquiv (E := E) (G := G)
  -- Real Lie subalgebra `S_R` corresponding to `complexSpanLieSubalgebra E G K`.
  let S_R : LieSubalgebra ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    { carrier := r '' (complexSpanLieSubalgebra E G K : Set (GroupLieAlgebra 𝓘(ℂ, E) G))
      zero_mem' := ⟨0, (complexSpanLieSubalgebra E G K).zero_mem, map_zero r⟩
      add_mem' := by
        rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
        exact ⟨X + Y, (complexSpanLieSubalgebra E G K).add_mem hX hY, map_add r X Y⟩
      smul_mem' := by
        rintro c _ ⟨X, hX, rfl⟩
        exact ⟨(c : ℂ) • X, (complexSpanLieSubalgebra E G K).smul_mem (c : ℂ) hX, by simp⟩
      lie_mem' := by
        rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
        exact ⟨⁅X, Y⁆, (complexSpanLieSubalgebra E G K).lie_mem hX hY,
          realificationDerivationEquiv_lie X Y⟩ }
  -- Identify `complexSpanIntegralSubgroup E G K = Subgroup.closure (lieExp '' S_R)`.
  have hKstar_eq : complexSpanIntegralSubgroup E G K =
      Subgroup.closure
        (lieExp (I := 𝓘(ℝ, E)) '' (S_R : Set (LeftInvariantDerivation 𝓘(ℝ, E) G))) := by
    rw [complexSpanIntegralSubgroup_def]
    congr 1
    ext g
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨r X, ⟨X, hX, rfl⟩, (complexLieExp_def X).symm⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      exact ⟨X, hX, complexLieExp_def X⟩
  -- `K` is maximal compact in `G`, hence connected and contained in `K*`.
  have hK_max : K.IsMaximalCompact :=
    Subgroup.isMaximalCompact_iff.mpr ⟨hK.prop, fun _ hL hle ↦ hK.eq_of_le hL hle⟩
  have hG_lie : _root_.TopologicalGroup.IsFiniteDimRealLieGroup G :=
    _root_.TopologicalGroup.isFiniteDimRealLieGroup_of_lieGroup (E := E) (G := G)
  obtain ⟨K', hKK', hK'_max, eG, _⟩ :=
    PaperLib.TopologicalGroup.exists_maxCompact_prod_euclidean_fixing_subgroup hG_lie hK.prop
  have hK'_eq : K' = K := (hK_max.eq_of_le hK'_max.isCompact hKK').symm
  subst K'
  have _ : ConnectedSpace K :=
    (Prod.fst_surjective.comp eG.symm.surjective).connectedSpace
      (continuous_fst.comp eG.symm.continuous)
  have hKLie_le : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K ≤ S_R := fun D hD ↦
    ⟨r.symm D, mem_complexSpanLieSubalgebra_of_mem_real hD, r.apply_symm_apply D⟩
  have hK_le : K ≤ Subgroup.closure
      (lieExp (I := 𝓘(ℝ, E)) '' (S_R : Set (LeftInvariantDerivation 𝓘(ℝ, E) G))) := by
    let dK := EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, E)) hK.prop.isClosed
    let EK := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K).toSubmodule
    let _ : ChartedSpace EK K := dK.chartedSpace
    let _ : LieGroup 𝓘(ℝ, EK) ∞ K := dK.lieGroup
    have _ : FiniteDimensional ℝ EK := inferInstance
    have hK_gen : Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, EK)) (G := K))) = ⊤ :=
      TauCeti.closure_range_lieExp_eq_top
    intro k hk
    have hk_top : (⟨k, hk⟩ : K) ∈ Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, EK)) (G := K))) :=
      hK_gen.symm ▸ Subgroup.mem_top _
    have hmap : (Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, EK)) (G := K)))).map K.subtype ≤
        Subgroup.closure
          (lieExp (I := 𝓘(ℝ, E)) '' (S_R : Set (LeftInvariantDerivation 𝓘(ℝ, E) G))) := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
      have h1 := map_lieExp dK.subtypeVal X
      dsimp only at h1
      rw [← dK.lieMapSubtypeVal_apply, dK.subtypeVal_apply] at h1
      exact Subgroup.subset_closure
        ⟨dK.lieMapSubtypeVal X,
          hKLie_le (dK.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup X), h1.symm⟩
    exact hmap ⟨⟨k, hk⟩, hk_top, rfl⟩
  -- Apply the real closedness theorem.
  have hclosed : IsClosed ((complexSpanIntegralSubgroup E G K : Subgroup G) : Set G) := by
    rw [hKstar_eq]
    exact PaperLib.LieGroup.isClosed_closure_lieExp_of_lieSubalgebra_le S_R hK_max hKLie_le hK_le
  have hlie_eq :
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) (complexSpanIntegralSubgroup E G K) = S_R := by
    rw [hKstar_eq]
    exact PaperLib.LieGroup.lieSubalgebraOfSubgroup_closure_lieExp_eq_of_isClosed (I := 𝓘(ℝ, E))
      G S_R (hKstar_eq ▸ hclosed)
  have hKstar : IsComplexLieSubgroup E (complexSpanIntegralSubgroup E G K) := by
    refine isComplexLieSubgroup_iff.mpr ⟨hclosed, fun X hX z ↦ ?_⟩
    have hrX :
        r X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) (complexSpanIntegralSubgroup E G K) := by
      rw [mem_lieSubalgebraOfSubgroup hclosed]
      intro t
      have ht := hX t
      rwa [complexLieExp_def, map_smul] at ht
    rw [hlie_eq] at hrX
    rcases hrX with ⟨Y, hY, hYX⟩
    have hXY : X = Y := r.injective hYX.symm
    subst hXY
    exact complexLieExp_mem_complexSpanIntegralSubgroup
      ((complexSpanLieSubalgebra E G K).smul_mem z hY)
  refine ⟨hKstar, ?_⟩
  ext X
  change X ∈ complexLieSubalgebra E (complexSpanIntegralSubgroup E G K) hKstar ↔
    X ∈ complexSpanLieSubalgebra E G K
  rw [mem_complexLieSubalgebra_iff_real hKstar]
  constructor
  · intro hX
    have hrX :
        r X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) (complexSpanIntegralSubgroup E G K) := by
      rw [mem_lieSubalgebraOfSubgroup hclosed]
      intro t
      have ht := hX t
      rwa [complexLieExp_def, map_smul] at ht
    rw [hlie_eq] at hrX
    rcases hrX with ⟨Y, hY, hYX⟩
    exact (r.injective hYX.symm) ▸ hY
  · intro hX t
    have hsmul : (t : ℂ) • X ∈ complexSpanLieSubalgebra E G K :=
      (complexSpanLieSubalgebra E G K).smul_mem (t : ℂ) hX
    simpa [Complex.real_smul] using complexLieExp_mem_complexSpanIntegralSubgroup hsmul

end ComplexSpanClosed

end PaperLib.ComplexLieGroup
