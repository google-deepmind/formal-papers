/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth
public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import TauCeti.AlgebraicTopology.UniversalCover.Torus.Lattice
public import TauCeti.Topology.Covering.IsFiniteCover
public import TauCeti.Topology.Homotopy.SerreFibration.Exact

import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Virtually Abelian Groups, Torsion Abelianizations, and Topological Bridges

Equivalence and closure theory for `Group.IsVirtuallyAbelian` (bridging directly to
`Group.IsVirtuallyCommutative` in `PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth`),
normal finite-index abelian cores via `Subgroup.normalCore`, finiteness of finitely generated
virtually abelian groups whose finite-index subgroups have torsion (or finite) abelianization, and
fundamental-group bridges for discrete lattice quotients, finite covering maps, and Serre
fibrations with simply connected fibers, together with (under standard Lean axioms) `[Nontrivial]`
and negative
sharpness witnesses.

## Main declarations

- **Equivalence and closure laws for `Group.IsVirtuallyAbelian`**:
  `Group.IsVirtuallyAbelian.toIsVirtuallyCommutative`,
  `Group.IsVirtuallyCommutative.isVirtuallyAbelian`,
  `Group.isVirtuallyAbelian_iff_isVirtuallyCommutative`,
  `Group.IsVirtuallyAbelian.of_injective_hom`,
  `Subgroup.isVirtuallyAbelian_iff_of_finiteIndex`,
  `Group.IsVirtuallyAbelian.of_subgroup_finiteIndex`,
  `Group.IsVirtuallyAbelian.of_range_finiteIndex`,
  `Group.IsVirtuallyAbelian.exists_normal_finiteIndex_isMulCommutative`,
  `Group.IsVirtuallyAbelian.isVirtuallyNilpotent`,
  `Group.IsAbstractlyCommensurable.isVirtuallyAbelian_iff`.
- **Finitely generated virtually abelian groups with torsion abelianizations**:
  `Group.finite_of_fg_of_isMulCommutative_of_torsion`,
  `Group.finite_of_fg_of_isVirtuallyAbelian_of_forall_torsion_abelianization`,
  `Group.finite_of_fg_of_isVirtuallyAbelian_of_forall_finite_abelianization`.
- **Topological fundamental-group, covering, and Serre-fibration bridges**:
  `AddSubgroup.isMulCommutative_fundamentalGroup_orbitRelQuotient`,
  `AddSubgroup.isVirtuallyAbelian_fundamentalGroup_orbitRelQuotient`,
  `TauCeti.IsFiniteCover.finiteIndex_range_fundamentalGroupMap`,
  `TauCeti.IsFiniteCover.isVirtuallyAbelian_fundamentalGroup_iff`,
  `TauCeti.TopCat.isVirtuallyAbelian_fundamentalGroup_of_serreFibration`.
- **Under standard Lean axioms, non-vacuity and sharpness witnesses**:
  `Group.isVirtuallyAbelian_multiplicative_int_prod`, `DihedralGroup.isVirtuallyAbelian`,
  `Group.dihedralGroup_three_virtuallyAbelian_witness`,
  `Group.not_isVirtuallyAbelian_freeGroup_two`.

## References

* Shin-ichi Matsumura, Chenghao Qing, *On compact K\"ahler manifolds with pseudo-effective
  tangent bundle*, arXiv:2502.00623 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

/-! ### 1. Equivalence and Closure Laws for `Group.IsVirtuallyAbelian` -/

namespace Group

section EquivalenceAndClosure

/-- Every virtually abelian group (`Group.IsVirtuallyAbelian`) is virtually commutative
(`Group.IsVirtuallyCommutative`). -/
theorem IsVirtuallyAbelian.toIsVirtuallyCommutative {G : Type*} [Group G]
    (hG : IsVirtuallyAbelian G) : IsVirtuallyCommutative G :=
  let ⟨H, hcomm, hfi⟩ := hG
  ⟨⟨H, hfi, hcomm⟩⟩

/-- Every virtually commutative group (`Group.IsVirtuallyCommutative`) is virtually abelian
(`Group.IsVirtuallyAbelian`). -/
theorem IsVirtuallyCommutative.isVirtuallyAbelian {G : Type*} [Group G]
    [IsVirtuallyCommutative G] : IsVirtuallyAbelian G :=
  let ⟨H, hfi, hcomm⟩ := IsVirtuallyCommutative.exists_finiteIndex_isMulCommutative (G := G)
  ⟨H, hcomm, hfi⟩

/-- A group is virtually abelian if and only if it is virtually commutative. -/
theorem isVirtuallyAbelian_iff_isVirtuallyCommutative (G : Type*) [Group G] :
    IsVirtuallyAbelian G ↔ IsVirtuallyCommutative G :=
  ⟨IsVirtuallyAbelian.toIsVirtuallyCommutative, fun h ↦
    @IsVirtuallyCommutative.isVirtuallyAbelian G _ h⟩

/-- Virtual abelianity pulls back along any injective group homomorphism `f : G →* H`. -/
theorem IsVirtuallyAbelian.of_injective_hom {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (hH : IsVirtuallyAbelian H) : IsVirtuallyAbelian G :=
  (MulEquiv.isVirtuallyAbelian_iff (MonoidHom.ofInjective hf)).mpr (hH.subgroup f.range)

end EquivalenceAndClosure

end Group

namespace Subgroup

/-- Two-way finite-index permanence of virtual abelianity: for any finite-index subgroup `H ≤ G`,
`G` is virtually abelian if and only if `H` is virtually abelian. -/
theorem isVirtuallyAbelian_iff_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : Group.IsVirtuallyAbelian G ↔ Group.IsVirtuallyAbelian H := by
  simp only [Group.isVirtuallyAbelian_iff_isVirtuallyCommutative]
  exact Group.isVirtuallyCommutative_iff_of_finiteIndex H

end Subgroup

namespace Group

section FiniteIndexAndNormalCore

/-- Upward finite-index permanence for virtual abelianity: if `H ≤ G` has finite index and is
virtually abelian, then `G` is virtually abelian. -/
theorem IsVirtuallyAbelian.of_subgroup_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] (hH : IsVirtuallyAbelian H) : IsVirtuallyAbelian G :=
  (H.isVirtuallyAbelian_iff_of_finiteIndex).mpr hH

/-- Forward transfer along a homomorphism with finite-index range: if `f : G →* H` has finite-index
range and `G` is virtually abelian, then `H` is virtually abelian. -/
theorem IsVirtuallyAbelian.of_range_finiteIndex {G H : Type*} [Group G] [Group H] (f : G →* H)
    [f.range.FiniteIndex] (hG : IsVirtuallyAbelian G) : IsVirtuallyAbelian H := by
  obtain ⟨K, hK_comm, hK_fi⟩ := (isVirtuallyAbelian_iff G).mp hG
  have : K.FiniteIndex := hK_fi
  have hmap_fi : (K.map f.rangeRestrict).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective K f.rangeRestrict_surjective
  have hsub_fi : ((K.map f.rangeRestrict).map f.range.subtype).FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hmap_fi.index_ne_zero Subgroup.index_ne_zero⟩
  have hsub_comm : IsMulCommutative ↥((K.map f.rangeRestrict).map f.range.subtype) := by
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
    obtain ⟨a', ha', ha_eq⟩ := a.property
    obtain ⟨b', hb', hb_eq⟩ := b.property
    obtain ⟨x, hx, hx_eq⟩ := ha'
    obtain ⟨y, hy, hy_eq⟩ := hb'
    have hxy : (⟨x, hx⟩ : K) * ⟨y, hy⟩ = ⟨y, hy⟩ * ⟨x, hx⟩ :=
      mul_comm' (⟨x, hx⟩ : K) (⟨y, hy⟩ : K)
    have hxyG : x * y = y * x := congrArg Subtype.val hxy
    have ha_val : (a : H) = f x := by
      rw [← ha_eq, ← hx_eq]
      rfl
    have hb_val : (b : H) = f y := by
      rw [← hb_eq, ← hy_eq]
      rfl
    simp only [Subgroup.coe_mul, ha_val, hb_val, ← map_mul, hxyG]
  exact (isVirtuallyAbelian_iff H).mpr ⟨_, hsub_comm, hsub_fi⟩

/-- Every virtually abelian group contains a normal finite-index commutative subgroup, obtained as
the normal core of any finite-index commutative subgroup. -/
theorem IsVirtuallyAbelian.exists_normal_finiteIndex_isMulCommutative {G : Type*} [Group G]
    (hG : IsVirtuallyAbelian G) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ IsMulCommutative N := by
  obtain ⟨H, hH_comm, hH_fi⟩ := (isVirtuallyAbelian_iff G).mp hG
  have : H.FiniteIndex := hH_fi
  have hN_comm : IsMulCommutative H.normalCore :=
    ⟨⟨fun a b ↦ Subtype.ext <| congrArg (Subtype.val : H → G) <|
      mul_comm' (⟨a.val, H.normalCore_le a.property⟩ : H) ⟨b.val, H.normalCore_le b.property⟩⟩⟩
  exact ⟨H.normalCore, H.normalCore_normal, inferInstance, hN_comm⟩

/-- Every virtually abelian group is virtually nilpotent. -/
theorem IsVirtuallyAbelian.isVirtuallyNilpotent {G : Type*} [Group G]
    (hG : IsVirtuallyAbelian G) : IsVirtuallyNilpotent G :=
  have := hG.toIsVirtuallyCommutative
  IsVirtuallyCommutative.isVirtuallyNilpotent

/-- Virtual abelianity is an abstract commensurability invariant across arbitrary groups. -/
theorem IsAbstractlyCommensurable.isVirtuallyAbelian_iff {G₁ : Type*} [Group G₁]
    {G₂ : Type*} [Group G₂] (h : IsAbstractlyCommensurable G₁ G₂) :
    IsVirtuallyAbelian G₁ ↔ IsVirtuallyAbelian G₂ := by
  simp only [isVirtuallyAbelian_iff_isVirtuallyCommutative]
  exact h.isVirtuallyCommutative_iff

end FiniteIndexAndNormalCore

/-! ### 2. Finitely Generated Virtually Abelian Groups with Torsion Abelianizations -/

section FGTorsionAbelianization

/-- A finitely generated commutative group whose elements all have finite order is finite. -/
theorem finite_of_fg_of_isMulCommutative_of_torsion (G : Type*) [Group G] [Group.FG G]
    [IsMulCommutative G] (htor : ∀ g : G, IsOfFinOrder g) : Finite G := by
  let inst : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
  exact @CommGroup.finite_of_fg_isMulTorsion G inst ‹_› htor

/-- If `G` is finitely generated and virtually abelian, and every finite-index subgroup `H ≤ G` has
torsion abelianization `Abelianization H`, then `G` is finite. -/
theorem finite_of_fg_of_isVirtuallyAbelian_of_forall_torsion_abelianization (G : Type*) [Group G]
    [Group.FG G] (hva : IsVirtuallyAbelian G)
    (htor : ∀ H : Subgroup G, H.FiniteIndex → ∀ x : Group.Abelianization H, IsOfFinOrder x) :
    Finite G := by
  obtain ⟨H, hH_comm, hH_fi⟩ := (isVirtuallyAbelian_iff G).mp hva
  have : H.FiniteIndex := hH_fi
  have : Group.FG H := (fg_iff_fg_of_finiteIndex H).mp ‹_›
  let inst : CommGroup H := { (inferInstance : Group H) with mul_comm := mul_comm' }
  let e : H ≃* Group.Abelianization H := @Group.Abelianization.equivOfComm H inst
  have hH_tor : ∀ h : H, IsOfFinOrder h := fun h ↦
    (e.injective.isOfFinOrder_iff (f := e.toMonoidHom)).mp (htor H hH_fi (e h))
  have hH_fin : Finite H := finite_of_fg_of_isMulCommutative_of_torsion H hH_tor
  have hQ_fin : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  exact Finite.of_equiv ((G ⧸ H) × H) Subgroup.groupEquivQuotientProdSubgroup.symm

/-- If `G` is finitely generated and virtually abelian, and every finite-index subgroup `H ≤ G` has
finite abelianization `Abelianization H`, then `G` is finite. -/
theorem finite_of_fg_of_isVirtuallyAbelian_of_forall_finite_abelianization (G : Type*) [Group G]
    [Group.FG G] (hva : IsVirtuallyAbelian G)
    (hfin : ∀ H : Subgroup G, H.FiniteIndex → Finite (Group.Abelianization H)) :
    Finite G :=
  finite_of_fg_of_isVirtuallyAbelian_of_forall_torsion_abelianization G hva fun H hH x ↦
    @isOfFinOrder_of_finite (Group.Abelianization H) _ (hfin H hH) x

end FGTorsionAbelianization

end Group

/-! ### 3. Topological Fundamental-Group, Covering, and Serre-Fibration Bridges -/

namespace AddSubgroup

section OrbitRelQuotient

/-- The fundamental group of the orbit quotient `E / L` of a simply connected topological abelian
group `E` by a discrete subgroup `L` is commutative (isomorphic to `Multiplicative L`). -/
theorem isMulCommutative_fundamentalGroup_orbitRelQuotient {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (L : AddSubgroup E) [DiscreteTopology L]
    [SimplyConnectedSpace E] (x : AddAction.orbitRel.Quotient L E) :
    IsMulCommutative (FundamentalGroup (AddAction.orbitRel.Quotient L E) x) :=
  let e := L.orbitRelQuotientFundamentalGroupEquiv x
  ⟨⟨fun a b ↦ e.injective (by simp only [map_mul, mul_comm])⟩⟩

/-- The fundamental group of the orbit quotient `E / L` of a simply connected topological abelian
group `E` by a discrete subgroup `L` is virtually abelian. -/
theorem isVirtuallyAbelian_fundamentalGroup_orbitRelQuotient {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (L : AddSubgroup E) [DiscreteTopology L]
    [SimplyConnectedSpace E] (x : AddAction.orbitRel.Quotient L E) :
    Group.IsVirtuallyAbelian (FundamentalGroup (AddAction.orbitRel.Quotient L E) x) :=
  have := L.isMulCommutative_fundamentalGroup_orbitRelQuotient x
  Group.IsVirtuallyAbelian.of_isMulCommutative

end OrbitRelQuotient

end AddSubgroup

namespace TauCeti

namespace IsFiniteCover

/-- For a finite cover `p : E → B` with path-connected total space `E`, the induced map on
fundamental groups `FundamentalGroup E e →* FundamentalGroup B (p e)` has finite-index range. -/
theorem finiteIndex_range_fundamentalGroupMap {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [PathConnectedSpace E] {p : E → B} (hp : IsFiniteCover p) (e : E) :
    (FundamentalGroup.map ⟨p, hp.isCoveringMap.continuous⟩ e).range.FiniteIndex := by
  have hcard : Nat.card (p ⁻¹' {p e}) =
      (FundamentalGroup.mapOfEq ⟨p, hp.isCoveringMap.continuous⟩ (rfl : p e = p e)).range.index :=
    hp.isCoveringMap.card_fiber_eq_index ⟨e, rfl⟩
  have hne : Nonempty (p ⁻¹' {p e}) := ⟨⟨e, rfl⟩⟩
  have hfin : Finite (p ⁻¹' {p e}) := hp.finite_fiber (p e)
  have hpos : 0 < Nat.card (p ⁻¹' {p e}) := Nat.card_pos
  have hmap : FundamentalGroup.mapOfEq ⟨p, hp.isCoveringMap.continuous⟩ (rfl : p e = p e) =
      FundamentalGroup.map ⟨p, hp.isCoveringMap.continuous⟩ e := by
    ext γ
    simp [FundamentalGroup.mapOfEq]
  rw [hmap] at hcard
  exact ⟨by rw [← hcard]; exact hpos.ne'⟩

/-- Virtual abelianity of fundamental groups is invariant under finite covers with path-connected
total space: if `p : E → B` is a finite cover with `[PathConnectedSpace E]`, then
`IsVirtuallyAbelian (FundamentalGroup E e) ↔ IsVirtuallyAbelian (FundamentalGroup B (p e))`. -/
theorem isVirtuallyAbelian_fundamentalGroup_iff {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [PathConnectedSpace E] {p : E → B} (hp : IsFiniteCover p) (e : E) :
    Group.IsVirtuallyAbelian (FundamentalGroup E e) ↔
      Group.IsVirtuallyAbelian (FundamentalGroup B (p e)) := by
  let f : FundamentalGroup E e →* FundamentalGroup B (p e) :=
    FundamentalGroup.map ⟨p, hp.isCoveringMap.continuous⟩ e
  have hf_inj : Function.Injective f := hp.isCoveringMap.map_injective e
  have hf_fi : f.range.FiniteIndex := hp.finiteIndex_range_fundamentalGroupMap e
  exact ⟨fun hE ↦ Group.IsVirtuallyAbelian.of_range_finiteIndex f hE,
    fun hB ↦ Group.IsVirtuallyAbelian.of_injective_hom f hf_inj hB⟩

end IsFiniteCover

namespace TopCat

/-- If `p : E ⟶ B` is a Serre fibration whose fiber `p.fiber b` at `b` has trivial fundamental
group at `e` (`Subsingleton (FundamentalGroup (p.fiber b) e)`) and `FundamentalGroup B b` is
virtually abelian, then `FundamentalGroup E e.1` is virtually abelian. -/
theorem isVirtuallyAbelian_fundamentalGroup_of_serreFibration {E B : TopCat.{u}} {p : E ⟶ B}
    (hp : serreFibrations p) {b : B} {e : p.fiber b}
    [Subsingleton (FundamentalGroup (p.fiber b) e)]
    (hB : Group.IsVirtuallyAbelian (FundamentalGroup B b)) :
    Group.IsVirtuallyAbelian (FundamentalGroup E e.val) := by
  have hsub : Subsingleton (HomotopyGroup (Fin 1) (p.fiber b) e) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := p.fiber b) (x := e)).subsingleton
  have hinj1 : Function.Injective
      (HomotopyGroup.map (N := Fin 1) p.hom (Set.mem_singleton_iff.1 e.property)) :=
    injective_homotopyGroupMap_of_subsingleton hp
  have hinj :
      Function.Injective (FundamentalGroup.mapOfEq p.hom (Set.mem_singleton_iff.1 e.property)) := by
    intro x y hxy
    apply HomotopyGroup.pi1EquivFundamentalGroup.symm.injective
    apply hinj1
    apply HomotopyGroup.pi1EquivFundamentalGroup.injective
    rw [HomotopyGroup.pi1EquivFundamentalGroup_map, HomotopyGroup.pi1EquivFundamentalGroup_map]
    simpa only [Equiv.apply_symm_apply] using hxy
  exact Group.IsVirtuallyAbelian.of_injective_hom _ hinj hB

end TopCat

end TauCeti

/-! ### 4. standard Lean axioms Non-Vacuity and Sharpness Witnesses -/

namespace DihedralGroup

/-- Every dihedral group `DihedralGroup n` (including `DihedralGroup 0`) is virtually abelian. -/
theorem isVirtuallyAbelian (n : ℕ) : Group.IsVirtuallyAbelian (DihedralGroup n) :=
  (DihedralGroup.instIsVirtuallyCommutative n).isVirtuallyAbelian

end DihedralGroup

namespace Group

section Witnesses

/-- `Multiplicative (ℤ × ℤ)` is virtually abelian (witnessing an infinite nontrivial commutative
carrier). -/
theorem isVirtuallyAbelian_multiplicative_int_prod :
    Nontrivial (Multiplicative (ℤ × ℤ)) ∧ Infinite (Multiplicative (ℤ × ℤ)) ∧
      IsVirtuallyAbelian (Multiplicative (ℤ × ℤ)) :=
  ⟨inferInstance, inferInstance, IsVirtuallyAbelian.of_isMulCommutative⟩

/-- `DihedralGroup 3` is a nontrivial, non-abelian, finitely generated virtually abelian group
whose finite-index subgroups all have finite (and torsion) abelianizations. -/
theorem dihedralGroup_three_virtuallyAbelian_witness :
    Nontrivial (DihedralGroup 3) ∧ ¬ IsMulCommutative (DihedralGroup 3) ∧
      Group.FG (DihedralGroup 3) ∧ IsVirtuallyAbelian (DihedralGroup 3) := by
  have hnt : Nontrivial (DihedralGroup 3) := ⟨⟨DihedralGroup.r 1, 1, by decide⟩⟩
  have hnc : ¬ IsMulCommutative (DihedralGroup 3) := fun h ↦
    (by decide : DihedralGroup.r (1 : ZMod 3) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1)
      (h.is_comm.comm (DihedralGroup.r 1) (DihedralGroup.sr 0))
  exact ⟨hnt, hnc, Monoid.fg_of_finite, DihedralGroup.isVirtuallyAbelian 3⟩

/-- `FreeGroup (Fin 2)` is not virtually abelian. -/
theorem not_isVirtuallyAbelian_freeGroup_two : ¬ IsVirtuallyAbelian (FreeGroup (Fin 2)) :=
  fun h ↦ not_isVirtuallyCommutative_freeGroup_two h.toIsVirtuallyCommutative

end Witnesses

end Group
