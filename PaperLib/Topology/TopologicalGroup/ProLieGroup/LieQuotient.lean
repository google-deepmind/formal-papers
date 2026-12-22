/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Module.ZLattice.DenseSubgroup
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.Geometry.Manifold.Algebra.TypeTags
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Commutative Lie Group Quotients, Finite Products, and Raïkov Completeness

This module establishes the structural Lie-group and Raïkov-completeness building blocks needed
for the general theory of pro-Lie groups (and especially abelian pro-Lie groups):

1. **Raïkov completeness**: every weakly locally compact topological group is Raïkov-complete
   (`PaperLib.TopologicalGroup.IsRaikovComplete.of_weaklyLocallyCompactSpace`), and every closed
   subgroup of a Raïkov-complete group is Raïkov-complete
   (`PaperLib.Subgroup.isRaikovComplete_of_isClosed`).
2. **Closed subgroups of finite-dimensional real vector spaces**: the largest real linear subspace
   contained in a closed additive subgroup `M ≤ E` (`PaperLib.AddSubgroup.realLineSubmodule M`),
   discreteness when `realLineSubmodule M = ⊥`
   (`PaperLib.AddSubgroup.discreteTopology_of_realLineSubmodule_eq_bot`), and the smooth
   finite-dimensional Lie group structure on `Multiplicative (E ⧸ M)`
   (`PaperLib.TopologicalGroup.isFiniteDimRealLieGroup_multiplicative_quotient_of_isClosed`).
3. **Commutative Lie quotients and finite products**: every Hausdorff quotient `G ⧸ K` of a
   commutative finite-dimensional smooth real Lie group by a closed subgroup is itself a
   finite-dimensional smooth real Lie group
   (`PaperLib.TopologicalGroup.IsFiniteDimRealLieGroup.quotient_of_isClosed`), and every finite
   product of finite-dimensional smooth real Lie groups is a finite-dimensional smooth real Lie
   group (`PaperLib.TopologicalGroup.IsFiniteDimRealLieGroup.pi`).

## Main definitions

- `PaperLib.AddSubgroup.realLineSubmodule`: largest real linear subspace contained in an additive
  subgroup of a real normed space.

## Main results

- `PaperLib.TopologicalGroup.IsRaikovComplete.of_weaklyLocallyCompactSpace`,
  `PaperLib.Subgroup.isRaikovComplete_of_isClosed`
- `PaperLib.AddSubgroup.discreteTopology_of_realLineSubmodule_eq_bot`,
  `PaperLib.TopologicalGroup.isFiniteDimRealLieGroup_multiplicative_quotient_of_isClosed`
- `PaperLib.TopologicalGroup.IsFiniteDimRealLieGroup.quotient_of_isClosed`
- `PaperLib.TopologicalGroup.IsFiniteDimRealLieGroup.pi`

## References

- K. H. Hofmann and S. A. Morris, *The Lie Theory of Connected Pro-Lie Groups*, European
  Mathematical Society, 2007, doi:10.4171/032, ISBN 978-3-03719-032-6.
- A. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis Press,
  2008, doi:10.2991/978-94-91216-35-0, ISBN 978-94-91216-35-0.
- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley,
  1966.
* Wolfgang Herfort, Karl H. Hofmann, Francesco G. Russo, *A short note on coproducts of abelian
  pro-Lie groups*, arXiv:2304.11544 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Pointwise Topology Uniformity

namespace PaperLib

section RaikovCompleteness

namespace TopologicalGroup

/-- Every weakly locally compact topological group is Raïkov-complete (complete in its bilateral
uniformity). -/
theorem IsRaikovComplete.of_weaklyLocallyCompactSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] :
    _root_.TopologicalGroup.IsRaikovComplete G := by
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  refine ⟨⟨fun {f} hf ↦ ?_⟩⟩
  have _ : f.NeBot := hf.1
  obtain ⟨K, hK_compact, hK_mem⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds (1 : G)
  have hf_le : f ×ˢ f ≤ 𝓤[IsTopologicalGroup.twoSidedUniformSpace G] := hf.2
  have ht : Tendsto (fun p : G × G ↦ p.1⁻¹ * p.2) (f ×ˢ f) (𝓝 1) :=
    tendsto_iff_comap.mpr
      (hf_le.trans (IsTopologicalGroup.twoSidedUniformSpace_le_leftUniformSpace G))
  obtain ⟨x, hx⟩ := (ht.eventually_mem hK_mem).curry.exists
  have hx_mem : (x • K) ∈ f := by
    filter_upwards [hx] with y hy
    simpa [Set.mem_smul_set_iff_inv_smul_mem] using hy
  have hKx_complete : IsComplete (x • K) := (hK_compact.smul x).isComplete
  obtain ⟨l, -, hl⟩ := hKx_complete f hf (Filter.le_principal_iff.mpr hx_mem)
  exact ⟨l, hl⟩

end TopologicalGroup

namespace Subgroup

/-- Every closed subgroup of a Raïkov-complete topological group is Raïkov-complete. -/
theorem isRaikovComplete_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [_root_.TopologicalGroup.IsRaikovComplete G] {H : _root_.Subgroup G}
    (hH : IsClosed (H : Set G)) : _root_.TopologicalGroup.IsRaikovComplete H := by
  let _ : UniformSpace H := IsTopologicalGroup.twoSidedUniformSpace H
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  refine ⟨⟨fun {f} hf ↦ ?_⟩⟩
  have hui : @IsUniformInducing H G (IsTopologicalGroup.twoSidedUniformSpace H)
      (IsTopologicalGroup.twoSidedUniformSpace G) Subtype.val :=
    IsTopologicalGroup.isUniformInducing_twoSided_of_isInducing (f := H.subtype)
      Topology.IsInducing.subtypeVal
  have hfG : @Cauchy G (IsTopologicalGroup.twoSidedUniformSpace G) (f.map Subtype.val) :=
    hf.map hui.uniformContinuous
  have _ : @CompleteSpace G (IsTopologicalGroup.twoSidedUniformSpace G) :=
    _root_.TopologicalGroup.IsRaikovComplete.completeSpace_twoSided
  have hH_complete : @IsComplete G (IsTopologicalGroup.twoSidedUniformSpace G) (H : Set G) :=
    hH.isComplete
  have hfG_le : f.map (Subtype.val : H → G) ≤ 𝓟 (H : Set G) :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr
        (Filter.Eventually.of_forall fun x ↦ x.property))
  obtain ⟨x, hxH, hconv⟩ := hH_complete (f.map Subtype.val) hfG hfG_le
  refine ⟨⟨x, hxH⟩, ?_⟩
  rw [hui.isInducing.nhds_eq_comap]
  exact Filter.tendsto_comap_iff.mpr hconv

end Subgroup

end RaikovCompleteness

section VectorSpaceQuotients

namespace AddSubgroup

/-- The largest real linear subspace contained in an additive subgroup $M$ of a real normed vector
space $E$, namely $\{x \in E \mid \forall r \in \mathbb{R},\; r \cdot x \in M\}$. -/
def realLineSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : _root_.AddSubgroup E) : Submodule ℝ E where
  carrier := {x : E | ∀ r : ℝ, r • x ∈ M}
  zero_mem' _ := by simp
  add_mem' hx hy r := by simpa [smul_add] using M.add_mem (hx r) (hy r)
  smul_mem' c _ hx r := by simpa [smul_smul] using hx (r * c)

/-- Definitional carrier characterization of `PaperLib.AddSubgroup.realLineSubmodule`. -/
lemma realLineSubmodule_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : _root_.AddSubgroup E) :
    (realLineSubmodule M : Set E) = {x : E | ∀ r : ℝ, r • x ∈ M} := by
  rfl

/-- Membership characterization of `PaperLib.AddSubgroup.realLineSubmodule`. -/
@[grind =]
theorem mem_realLineSubmodule_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : _root_.AddSubgroup E) (x : E) :
    x ∈ realLineSubmodule M ↔ ∀ r : ℝ, r • x ∈ M := by
  exact Iff.rfl

/-- A closed additive subgroup of a finite-dimensional real normed space that contains no nontrivial
real line is discrete. -/
theorem discreteTopology_of_realLineSubmodule_eq_bot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : _root_.AddSubgroup E}
    (hM : IsClosed (M : Set E))
    (htriv : realLineSubmodule M = ⊥) : DiscreteTopology M :=
  (_root_.AddSubgroup.discreteTopology_iff_forall_smul_mem_imp_eq_zero hM).mpr fun v hv ↦
    (Submodule.mem_bot ℝ).mp (htriv ▸ (hv : v ∈ realLineSubmodule M))

end AddSubgroup

namespace TopologicalGroup

open _root_.TopologicalGroup

/-- Every quotient of a finite-dimensional real normed space $E$ by a closed additive subgroup
$M \le E$, written multiplicatively as `Multiplicative (E ⧸ M)`, is a Hausdorff finite-dimensional
smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_multiplicative_quotient_of_isClosed {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M : _root_.AddSubgroup E)
    (hM : IsClosed (M : Set E)) :
    IsFiniteDimRealLieGroup (Multiplicative (E ⧸ M)) := by
  let V : Submodule ℝ E := PaperLib.AddSubgroup.realLineSubmodule M
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let e : (V × W) ≃L[ℝ] E := (V.prodEquivOfIsCompl W hVW).toContinuousLinearEquiv
  let p : E →L[ℝ] W := (ContinuousLinearMap.snd ℝ V W).comp e.symm.toContinuousLinearMap
  let Λ : _root_.AddSubgroup W := M.comap W.subtype.toAddMonoidHom
  have hΛ_closed : IsClosed (Λ : Set W) := hM.preimage continuous_subtypeVal
  have hΛ_triv : PaperLib.AddSubgroup.realLineSubmodule Λ = ⊥ := by
    refine eq_bot_iff.mpr fun w hw ↦ ?_
    have hw_V : (w : E) ∈ V := fun r ↦ by
      have hwr : r • w ∈ Λ := hw r
      change (r • w : E) ∈ M at hwr
      exact hwr
    have hw_inf : (w : E) ∈ V ⊓ W := ⟨hw_V, w.property⟩
    rw [hVW.disjoint.eq_bot, Submodule.mem_bot] at hw_inf
    exact Subtype.ext hw_inf
  have hΛ_disc : DiscreteTopology Λ :=
    PaperLib.AddSubgroup.discreteTopology_of_realLineSubmodule_eq_bot hΛ_closed hΛ_triv
  let q : E →+ W ⧸ Λ := (QuotientAddGroup.mk' Λ).comp p.toAddMonoidHom
  have hq_cont : Continuous q := QuotientAddGroup.continuous_mk.comp p.continuous
  have hp_open : IsOpenMap (p : E → W) := isOpenMap_snd.comp e.symm.toHomeomorph.isOpenMap
  have hq_open : IsOpenMap q := QuotientAddGroup.isOpenMap_coe.comp hp_open
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hpe : e (0, w) = (w : E) := by simp [e]
    have hpw : p (w : E) = w := by
      change (e.symm (w : E)).2 = w
      rw [← hpe, e.symm_apply_apply]
    exact ⟨(w : E), by change QuotientAddGroup.mk (p (w : E)) = _; rw [hpw]⟩
  have hq_ker : q.ker = M := by
    ext x
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk (p x) = 0 ↔ x ∈ M
    rw [QuotientAddGroup.eq_zero_iff]
    change (p x : E) ∈ M ↔ x ∈ M
    let vw := e.symm x
    have hx_eq : x = (vw.1 : E) + (vw.2 : E) := by
      calc x = e (e.symm x) := (e.apply_symm_apply x).symm
        _ = (vw.1 : E) + (vw.2 : E) := rfl
    have hpx : (p x : E) = (vw.2 : E) := rfl
    have hv_M : (vw.1 : E) ∈ M := by simpa using vw.1.property 1
    rw [hpx]
    conv_rhs => rw [hx_eq]
    exact ⟨fun h ↦ M.add_mem hv_M h, fun h ↦ by
      have h' := M.sub_mem h hv_M
      simpa using h'⟩
  let eqv1 : (E ⧸ q.ker) ≃ₜ+ (W ⧸ Λ) :=
    ContinuousAddEquiv.quotientKerEquivOfSurjective q (hq_open.isStrictMap hq_cont) hq_surj
  have heqv2 : (E ⧸ M) ≃ₜ+ (E ⧸ q.ker) :=
    { QuotientAddGroup.quotientAddEquivOfEq hq_ker.symm with
      continuous_toFun :=
        (QuotientAddGroup.isQuotientMap_mk M).continuous_iff.mpr QuotientAddGroup.continuous_mk
      continuous_invFun :=
        (QuotientAddGroup.isQuotientMap_mk q.ker).continuous_iff.mpr
          QuotientAddGroup.continuous_mk }
  let eqvMul : Multiplicative (E ⧸ M) ≃ₜ* Multiplicative (W ⧸ Λ) :=
    ContinuousAddEquiv.toMultiplicative (heqv2.trans eqv1)
  have _ : T3Space (W ⧸ Λ) := inferInstance
  have _ : T2Space (Multiplicative (W ⧸ Λ)) := inferInstance
  have hLie_W : IsFiniteDimRealLieGroup (Multiplicative (W ⧸ Λ)) :=
    isFiniteDimRealLieGroup_of_lieGroup (E := W)
  exact hLie_W.of_continuousMulEquiv eqvMul

end TopologicalGroup

end VectorSpaceQuotients

section CommutativeLieQuotients

namespace TopologicalGroup

open _root_.TopologicalGroup

private noncomputable def homeomorphAdditiveOfMul (G : Type*) [TopologicalSpace G] :
    G ≃ₜ Additive G where
  toFun := Additive.ofMul
  invFun := Additive.toMul
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_ofMul
  continuous_invFun := continuous_toMul

private theorem isFiniteDimRealLieGroup_quotient_of_isClosed_of_preconnected {G : Type*}
    [Group G] [TopologicalSpace G] [IsMulCommutative G] [PreconnectedSpace G]
    (hG : IsFiniteDimRealLieGroup G) (K : _root_.Subgroup G) (hK : IsClosed (K : Set G)) :
    IsFiniteDimRealLieGroup (G ⧸ K) := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : K.Normal := _root_.Subgroup.normal_of_isMulCommutative K
  have _ : T3Space (G ⧸ K) := inferInstance
  have _ : T2Space (Additive (G ⧸ K)) := (homeomorphAdditiveOfMul (G ⧸ K)).t2Space
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  let _ := hT2
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := hLie
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  have _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : G))
  let f : 𝔤 →+ Additive (G ⧸ K) :=
    { toFun := fun X ↦
        Additive.ofMul ((QuotientGroup.mk : G → G ⧸ K)
          (Additive.toMul (TauCeti.lieExpAddMonoidHom (I := 𝓡 d) (G := G) X)))
      map_zero' := by simp
      map_add' := fun X Y ↦ by
        rw [map_add, toMul_add, QuotientGroup.mk_mul, ofMul_mul] }
  have hf_cont : Continuous f :=
    continuous_ofMul.comp
      (QuotientGroup.continuous_mk.comp
        (continuous_toMul.comp (TauCeti.continuous_lieExpAddMonoidHom (I := 𝓡 d) (G := G))))
  have hf_open : IsOpenMap f := by
    have hcomp :
        (f : 𝔤 → Additive (G ⧸ K)) =
          (homeomorphAdditiveOfMul (G ⧸ K) ∘ QuotientGroup.mk ∘ Additive.toMul) ∘
            TauCeti.lieExpAddMonoidHom (I := 𝓡 d) (G := G) :=
      rfl
    rw [show (⇑f : 𝔤 → Additive (G ⧸ K)) = _ from hcomp]
    exact ((homeomorphAdditiveOfMul (G ⧸ K)).isOpenMap.comp
      (QuotientGroup.isOpenMap_coe.comp (homeomorphAdditiveOfMul G).symm.isOpenMap)).comp
        (TauCeti.isOpenMap_lieExpAddMonoidHom (I := 𝓡 d) (G := G))
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
    obtain ⟨X, hX⟩ :=
      TauCeti.lieExpAddMonoidHom_surjective_of_preconnectedSpace (I := 𝓡 d) (G := G)
        (Additive.ofMul g)
    exact ⟨X, by
      change Additive.ofMul (QuotientGroup.mk
        (Additive.toMul (TauCeti.lieExpAddMonoidHom (I := 𝓡 d) (G := G) X))) = y
      rw [hX]
      exact hg⟩
  have hf_ker_closed : IsClosed (f.ker : Set 𝔤) := by
    have heq : (f.ker : Set 𝔤) = f ⁻¹' {0} := by ext; simp
    rw [heq]
    exact isClosed_singleton.preimage hf_cont
  have hLie_quot : IsFiniteDimRealLieGroup (Multiplicative (𝔤 ⧸ f.ker)) :=
    isFiniteDimRealLieGroup_multiplicative_quotient_of_isClosed f.ker hf_ker_closed
  let eqv1 : (𝔤 ⧸ f.ker) ≃ₜ+ Additive (G ⧸ K) :=
    ContinuousAddEquiv.quotientKerEquivOfSurjective f (hf_open.isStrictMap hf_cont) hf_surj
  let eqv2 : Multiplicative (𝔤 ⧸ f.ker) ≃ₜ* Multiplicative (Additive (G ⧸ K)) :=
    ContinuousAddEquiv.toMultiplicative eqv1
  let eqv : Multiplicative (𝔤 ⧸ f.ker) ≃ₜ* (G ⧸ K) :=
    eqv2.trans (TauCeti.ContinuousMulEquiv.multiplicativeAdditive (G ⧸ K))
  exact hLie_quot.of_continuousMulEquiv eqv.symm

/-- Every quotient `G ⧸ K` of a commutative Hausdorff finite-dimensional smooth real Lie group
$G$ by a closed subgroup $K \le G$ is a Hausdorff finite-dimensional smooth real Lie group. -/
theorem IsFiniteDimRealLieGroup.quotient_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsMulCommutative G] (hG : IsFiniteDimRealLieGroup G) (K : _root_.Subgroup G)
    (hK : IsClosed (K : Set G)) :
    (let _ : K.Normal := _root_.Subgroup.normal_of_isMulCommutative K
     IsFiniteDimRealLieGroup (G ⧸ K)) := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : K.Normal := _root_.Subgroup.normal_of_isMulCommutative K
  have _ : T3Space (G ⧸ K) := inferInstance
  let U₀ : OpenSubgroup G :=
    ⟨_root_.Subgroup.connectedComponentOfOne G, hG.isOpen_connectedComponent 1⟩
  have hU₀_lie : IsFiniteDimRealLieGroup U₀ := hG.openSubgroup U₀
  have _ : PreconnectedSpace U₀ := Subtype.preconnectedSpace isPreconnected_connectedComponent
  have _ : IsMulCommutative U₀ := ⟨⟨fun a b ↦ Subtype.ext (mul_comm' a.val b.val)⟩⟩
  let q := QuotientGroup.mk' K
  have hV₀_open : IsOpen ((U₀.toSubgroup.map q : _root_.Subgroup (G ⧸ K)) : Set (G ⧸ K)) := by
    rw [_root_.Subgroup.coe_map]
    exact QuotientGroup.isOpenMap_coe _ U₀.isOpen
  let V₀ : OpenSubgroup (G ⧸ K) := ⟨U₀.toSubgroup.map q, hV₀_open⟩
  let f₀ : U₀ →* V₀ :=
    { toFun := fun u ↦ ⟨q u.val, _root_.Subgroup.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩
      map_one' := Subtype.ext (map_one q)
      map_mul' := fun a b ↦ Subtype.ext (map_mul q a.val b.val) }
  have hf₀_cont : Continuous f₀ :=
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal).subtype_mk _
  have hf₀_surj : Function.Surjective f₀ := by
    rintro ⟨y, hy⟩
    obtain ⟨u, hu, rfl⟩ := _root_.Subgroup.mem_map.mp hy
    exact ⟨⟨u, hu⟩, rfl⟩
  have hf₀_open : IsOpenMap f₀ := by
    intro W hW
    have hW_G : IsOpen ((Subtype.val : U₀ → G) '' W) := U₀.isOpen.isOpenMap_subtypeVal _ hW
    have hq_W : IsOpen ((q : G → G ⧸ K) '' ((Subtype.val : U₀ → G) '' W)) :=
      QuotientGroup.isOpenMap_coe _ hW_G
    have heq : f₀ '' W =
        (Subtype.val : V₀ → G ⧸ K) ⁻¹' ((q : G → G ⧸ K) '' ((Subtype.val : U₀ → G) '' W)) := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨u, huW, hu⟩
        refine ⟨u.val, ⟨u, huW, rfl⟩, congrArg Subtype.val hu⟩
      · rintro ⟨g, ⟨u, huW, rfl⟩, hg⟩
        exact ⟨u, huW, Subtype.ext hg⟩
    rw [heq]
    exact hq_W.preimage continuous_subtypeVal
  have hf₀_ker_closed : IsClosed (f₀.ker : Set U₀) := by
    have heq : (f₀.ker : Set U₀) = f₀ ⁻¹' {1} := by ext; simp
    rw [heq]
    exact isClosed_singleton.preimage hf₀_cont
  have hQuot_lie : IsFiniteDimRealLieGroup (U₀ ⧸ f₀.ker) :=
    isFiniteDimRealLieGroup_quotient_of_isClosed_of_preconnected hU₀_lie f₀.ker hf₀_ker_closed
  let eqv : (U₀ ⧸ f₀.ker) ≃ₜ* V₀ :=
    ContinuousMulEquiv.quotientKerEquivOfSurjective f₀ (hf₀_open.isStrictMap hf₀_cont) hf₀_surj
  have hV₀_lie : IsFiniteDimRealLieGroup V₀ := hQuot_lie.of_continuousMulEquiv eqv.symm
  exact isFiniteDimRealLieGroup_of_openSubgroup V₀ hV₀_lie

private theorem isFiniteDimRealLieGroup_pi_fin : ∀ (n : ℕ) (G : Fin n → Type*)
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)],
    (∀ i, IsFiniteDimRealLieGroup (G i)) → IsFiniteDimRealLieGroup (∀ i, G i)
  | 0, G, _, _, _ => by
    have _ : Subsingleton (∀ i : Fin 0, G i) := inferInstance
    have _ : DiscreteTopology (∀ i : Fin 0, G i) := inferInstance
    exact isFiniteDimRealLieGroup_of_discreteTopology _
  | n + 1, G, _, _, hG => by
    have h0 : IsFiniteDimRealLieGroup (G 0) := hG 0
    have htail : IsFiniteDimRealLieGroup (∀ i : Fin n, G i.succ) :=
      isFiniteDimRealLieGroup_pi_fin n (fun i ↦ G i.succ) fun i ↦ hG i.succ
    let e : (∀ i : Fin (n + 1), G i) ≃ₜ* (G 0 × ∀ i : Fin n, G i.succ) :=
      { toFun := fun x ↦ (x 0, fun i ↦ x i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun x ↦ by
          ext i
          refine Fin.cases rfl (fun j ↦ ?_) i
          rfl
        right_inv := fun ⟨a, b⟩ ↦ by
          ext <;> simp
        map_mul' := fun x y ↦ rfl
        continuous_toFun :=
          (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
        continuous_invFun := continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i }
    exact (h0.prod htail).of_continuousMulEquiv e

/-- Every finite product of Hausdorff finite-dimensional smooth real Lie groups is a Hausdorff
finite-dimensional smooth real Lie group. -/
theorem IsFiniteDimRealLieGroup.pi {ι : Type*} [Finite ι] (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (hG : ∀ i, IsFiniteDimRealLieGroup (G i)) :
    IsFiniteDimRealLieGroup (∀ i, G i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hfin : IsFiniteDimRealLieGroup (∀ k : Fin n, G (e.symm k)) :=
    isFiniteDimRealLieGroup_pi_fin n (fun k ↦ G (e.symm k)) fun k ↦ hG (e.symm k)
  let h : (∀ k : Fin n, G (e.symm k)) ≃ₜ (∀ i : ι, G i) := Homeomorph.piCongrLeft e.symm
  let eqv : (∀ i : ι, G i) ≃ₜ* (∀ k : Fin n, G (e.symm k)) :=
    { toEquiv := h.symm.toEquiv
      map_mul' := fun x y ↦ by
        ext k
        change (h.symm (x * y)) k = h.symm x k * h.symm y k
        rw [show ⇑h.symm = (· <| e.symm ·) from Homeomorph.piCongrLeft_symm_apply e.symm]
        rfl
      continuous_toFun := h.symm.continuous
      continuous_invFun := h.continuous }
  exact hfin.of_continuousMulEquiv eqv

end TopologicalGroup

end CommutativeLieQuotients

end PaperLib
