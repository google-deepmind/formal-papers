/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.NormalQuotient
public import Mathlib.GroupTheory.Solvable

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.Int
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Classification
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Maximal Compact Subgroups, the Lie Solvable Radical, and Codimension-One Solvable Quotients

This module develops maximal compact subgroups (`Subgroup.IsMaximalCompact`) and the intrinsic
maximal-compact dimension invariant `TopologicalGroup.maxCompactDim`, constructs the connected
solvable radical `TopologicalGroup.lieRadical` of a finite-dimensional real Lie group, and proves
that every connected solvable real Lie group of positive smooth dimension admits a connected
closed normal subgroup of smooth codimension `1` under standard Lean axioms.

## Main declarations

* `Subgroup.IsMaximalCompact`, `TopologicalGroup.maxCompactDim`, `TopologicalGroup.lieRadical`,
  `TopologicalGroup.maxCompactDim_intSubgroupReal_counterexample`,
  `TopologicalGroup.isConnSolvableClosedNormal_lieRadical`,
  `TopologicalGroup.lieRadical_quotient_lieRadical_eq_bot`,
  `TopologicalGroup.exists_closed_normal_connected_codim_one_of_isSolvable`.

## References

* Takashi Satomi, *Inequality on the optimal constant of Young's convolution inequality for
  locally compact groups and their closed subgroups*, arXiv:2302.01084 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function Set TopologicalSpace Topology
open scoped commutatorElement ContDiff Manifold Pointwise Topology

namespace Subgroup

/-- A subgroup `K ≤ G` is *maximal compact* if `(K : Set G)` is compact and maximal. -/
def IsMaximalCompact {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧ ∀ K' : Subgroup G, IsCompact (K' : Set G) → K ≤ K' → K = K'

/-- Unapplied definitional equation for `Subgroup.IsMaximalCompact`. -/
theorem isMaximalCompact_def {G : Type*} [Group G] [TopologicalSpace G] :
    IsMaximalCompact (G := G) = fun K : Subgroup G ↦
      IsCompact (K : Set G) ∧ ∀ K' : Subgroup G, IsCompact (K' : Set G) → K ≤ K' → K = K' := by
  unfold IsMaximalCompact; rfl

/-- Characterization of `Subgroup.IsMaximalCompact`. -/
@[simp, grind =] theorem isMaximalCompact_iff {G : Type*} [Group G] [TopologicalSpace G]
    {K : Subgroup G} : K.IsMaximalCompact ↔
      IsCompact (K : Set G) ∧ ∀ K' : Subgroup G, IsCompact (K' : Set G) → K ≤ K' → K = K' := by
  unfold IsMaximalCompact; rfl

/-- Every maximal compact subgroup is compact as a subset of `G`. -/
theorem IsMaximalCompact.isCompact {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
    (hK : K.IsMaximalCompact) : IsCompact (K : Set G) := (isMaximalCompact_iff.mp hK).1

/-- Every maximal compact subgroup is compact in the subtype topology. -/
theorem IsMaximalCompact.compactSpace {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
    (hK : K.IsMaximalCompact) : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact

/-- In a Hausdorff group, every maximal compact subgroup is closed. -/
theorem IsMaximalCompact.isClosed {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    {K : Subgroup G} (hK : K.IsMaximalCompact) : IsClosed (K : Set G) := hK.isCompact.isClosed

/-- Maximality elimination rule for `Subgroup.IsMaximalCompact`. -/
theorem IsMaximalCompact.eq_of_le {G : Type*} [Group G] [TopologicalSpace G] {K K' : Subgroup G}
    (hK : K.IsMaximalCompact) (hK' : IsCompact (K' : Set G)) (hle : K ≤ K') : K = K' :=
  (isMaximalCompact_iff.mp hK).2 K' hK' hle

/-- Topological group isomorphisms preserve maximal compact subgroups. -/
theorem IsMaximalCompact.map_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {K : Subgroup G} (hK : K.IsMaximalCompact) (e : G ≃ₜ* H) :
    (K.map e.toMulEquiv.toMonoidHom).IsMaximalCompact := by
  rw [isMaximalCompact_iff]
  refine ⟨by rw [Subgroup.coe_map]; exact hK.isCompact.image e.continuous, fun K' hK' hle ↦ ?_⟩
  let L : Subgroup G := K'.map e.symm.toMulEquiv.toMonoidHom
  have hL : IsCompact (L : Set G) := by rw [Subgroup.coe_map]; exact hK'.image e.symm.continuous
  have heq : K = L := hK.eq_of_le hL fun x hx ↦ ⟨e x, hle ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  exact le_antisymm hle fun y hy ↦ ⟨e.symm y, heq ▸ ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

/-- In a compact group `G`, `⊤` is maximal compact. -/
theorem isMaximalCompact_top_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] : (⊤ : Subgroup G).IsMaximalCompact :=
  isMaximalCompact_iff.mpr ⟨by simpa using isCompact_univ, fun _ _ hle ↦ (top_unique hle).symm⟩

/-- In a compact group `G`, `⊤` is the unique maximal compact subgroup. -/
theorem isMaximalCompact_iff_eq_top_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {K : Subgroup G} : K.IsMaximalCompact ↔ K = ⊤ :=
  ⟨fun hK ↦ hK.eq_of_le (by simpa using isCompact_univ) le_top,
    fun h ↦ h ▸ isMaximalCompact_top_of_compactSpace⟩

/-- A subgroup `N ≤ G` is *connected solvable closed normal* if normal, closed, preconnected, and
solvable. -/
def IsConnSolvableClosedNormal {G : Type*} [Group G] [TopologicalSpace G] (N : Subgroup G) :
    Prop := N.Normal ∧ IsClosed (N : Set G) ∧ IsPreconnected (N : Set G) ∧ Group.IsSolvable N

/-- Unapplied definitional equation for `Subgroup.IsConnSolvableClosedNormal`. -/
theorem isConnSolvableClosedNormal_def {G : Type*} [Group G] [TopologicalSpace G] :
    IsConnSolvableClosedNormal (G := G) = fun N : Subgroup G ↦
      N.Normal ∧ IsClosed (N : Set G) ∧ IsPreconnected (N : Set G) ∧ Group.IsSolvable N := by
  unfold IsConnSolvableClosedNormal; rfl

/-- Characterization of `Subgroup.IsConnSolvableClosedNormal`. -/
@[simp, grind =] theorem isConnSolvableClosedNormal_iff {G : Type*} [Group G] [TopologicalSpace G]
    {N : Subgroup G} : N.IsConnSolvableClosedNormal ↔
      N.Normal ∧ IsClosed (N : Set G) ∧ IsPreconnected (N : Set G) ∧ Group.IsSolvable N := by
  unfold IsConnSolvableClosedNormal; rfl

private theorem IsConnSolvableClosedNormal.connectedSpace {G : Type*} [Group G]
    [TopologicalSpace G] {N : Subgroup G} (hN : N.IsConnSolvableClosedNormal) :
    ConnectedSpace N := @ConnectedSpace.mk N _
  (isPreconnected_iff_preconnectedSpace.mp (isConnSolvableClosedNormal_iff.mp hN).2.2.1) ⟨1⟩

private theorem commutator_topologicalClosure_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A B : Subgroup G) :
    ⁅A.topologicalClosure, B.topologicalClosure⁆ ≤ (⁅A, B⁆).topologicalClosure := by
  rw [Subgroup.commutator_def, Subgroup.closure_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
  have hstep1 : ∀ a ∈ A, ⁅a, y⁆ ∈ (⁅A, B⁆).topologicalClosure := fun a ha ↦ by
    have hc1 : Continuous fun b : G ↦ ⁅a, b⁆ := by simp only [commutatorElement_def]; fun_prop
    exact map_mem_closure hc1 hy fun b hb ↦ Subgroup.commutator_mem_commutator ha hb
  have hcl : IsClosed (((⁅A, B⁆).topologicalClosure : Subgroup G) : Set G) :=
    Subgroup.isClosed_topologicalClosure _
  change (fun a : G ↦ ⁅a, y⁆) x ∈ (((⁅A, B⁆).topologicalClosure : Subgroup G) : Set G)
  rw [← hcl.closure_eq]
  exact map_mem_closure (f := fun a : G ↦ ⁅a, y⁆)
    (by simp only [commutatorElement_def]; fun_prop) hx hstep1

private def ambientDerived {G : Type*} [Group G] (M : Subgroup G) : ℕ → Subgroup G
  | 0 => M
  | k + 1 => ⁅ambientDerived M k, ambientDerived M k⁆

private theorem map_derivedSeries_eq_ambientDerived {G : Type*} [Group G] (M : Subgroup G) :
    ∀ k : ℕ, (Subgroup.derivedSeries M k).map M.subtype = ambientDerived M k
  | 0 => by ext x; simp [Subgroup.derivedSeries_zero, ambientDerived]
  | k + 1 => by
      rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator,
        map_derivedSeries_eq_ambientDerived M k]; rfl

/-- In a Hausdorff topological group, the closure of any solvable subgroup is solvable. -/
theorem isSolvable_topologicalClosure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (M : Subgroup G) [hM : Group.IsSolvable M] :
    Group.IsSolvable M.topologicalClosure := by
  have hle : ∀ k : ℕ, ambientDerived M.topologicalClosure k ≤
      (ambientDerived M k).topologicalClosure := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
        exact (Subgroup.commutator_mono ih ih).trans (commutator_topologicalClosure_le _ _)
  obtain ⟨k, hk⟩ := hM; refine ⟨⟨k, ?_⟩⟩
  have hamb_bot : ambientDerived M k = ⊥ := by
    rw [← map_derivedSeries_eq_ambientDerived M k, hk, Subgroup.map_bot]
  have hbot_cl : (⊥ : Subgroup G).topologicalClosure = ⊥ := le_bot_iff.mp
    (Subgroup.topologicalClosure_minimal (⊥ : Subgroup G) le_rfl
      (by rw [Subgroup.coe_bot]; exact isClosed_singleton))
  have hsub :
      (Subgroup.derivedSeries M.topologicalClosure k).map M.topologicalClosure.subtype = ⊥ := by
    rw [map_derivedSeries_eq_ambientDerived]
    exact le_bot_iff.mp ((hle k).trans (by rw [hamb_bot, hbot_cl]))
  ext ⟨x, hx⟩; refine ⟨fun hx' ↦ Subtype.ext (Subgroup.mem_bot.mp ?_), fun h ↦ h ▸ one_mem _⟩
  rw [← hsub]; exact ⟨⟨x, hx⟩, hx', rfl⟩

/-- Upward directedness of `IsConnSolvableClosedNormal` under `(N₁ ⊔ N₂).topologicalClosure`. -/
theorem IsConnSolvableClosedNormal.sup_topologicalClosure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {N₁ N₂ : Subgroup G}
    (h₁ : N₁.IsConnSolvableClosedNormal) (h₂ : N₂.IsConnSolvableClosedNormal) :
    (N₁ ⊔ N₂).topologicalClosure.IsConnSolvableClosedNormal := by
  obtain ⟨_, _, h₁pre, _⟩ := isConnSolvableClosedNormal_iff.mp h₁
  obtain ⟨_, _, h₂pre, _⟩ := isConnSolvableClosedNormal_iff.mp h₂
  have _ : (N₁ ⊔ N₂).Normal := Subgroup.sup_normal N₁ N₂
  have hpre_sup : IsPreconnected ((N₁ ⊔ N₂ : Subgroup G) : Set G) := by
    rw [Subgroup.normal_mul, ← Set.image_mul_prod]
    exact (h₁pre.prod h₂pre).image _ continuous_mul.continuousOn
  let q₂ : N₂ →* G ⧸ N₁ := (QuotientGroup.mk' N₁).comp N₂.subtype
  have _ : Group.IsSolvable q₂.range := Group.isSolvable_of_surjective q₂.rangeRestrict_surjective
  have hmem_rng : ∀ z : (N₁ ⊔ N₂ : Subgroup G), QuotientGroup.mk' N₁ z.val ∈ q₂.range := by
    rintro ⟨z, hz⟩; change QuotientGroup.mk' N₁ z ∈ q₂.range
    have hz' : z ∈ (N₁ : Set G) * (N₂ : Set G) := by rw [← Subgroup.normal_mul]; exact hz
    rcases Set.mem_mul.mp hz' with ⟨n₁, hn₁, n₂, hn₂, hmul⟩; rw [← hmul]
    have h1 : QuotientGroup.mk' N₁ n₁ = 1 := MonoidHom.mem_ker.mp (by rwa [QuotientGroup.ker_mk'])
    exact ⟨⟨n₂, hn₂⟩, by rw [map_mul, h1, one_mul]; rfl⟩
  let g : (N₁ ⊔ N₂ : Subgroup G) →* q₂.range :=
    ((QuotientGroup.mk' N₁).comp (N₁ ⊔ N₂).subtype).codRestrict q₂.range hmem_rng
  have _ : Group.IsSolvable (N₁ ⊔ N₂ : Subgroup G) :=
    Group.isSolvable_of_ker_le_range (Subgroup.inclusion (le_sup_left : N₁ ≤ N₁ ⊔ N₂)) g
      fun ⟨x, _⟩ hker ↦ ⟨⟨x, by
        rw [← QuotientGroup.ker_mk' N₁, MonoidHom.mem_ker]
        exact congrArg Subtype.val (MonoidHom.mem_ker.mp hker)⟩, rfl⟩
  exact isConnSolvableClosedNormal_iff.mpr ⟨Subgroup.is_normal_topologicalClosure (N₁ ⊔ N₂),
    Subgroup.isClosed_topologicalClosure (N₁ ⊔ N₂),
    by rw [Subgroup.topologicalClosure_coe]; exact hpre_sup.closure,
    isSolvable_topologicalClosure (N₁ ⊔ N₂)⟩

end Subgroup

namespace TopologicalGroup

private def subgroupMapContinuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (K : Subgroup G) (e : G ≃ₜ* H) :
    K ≃ₜ* K.map e.toMulEquiv.toMonoidHom where
  toFun x := ⟨e x.val, x.val, x.property, rfl⟩
  invFun y := ⟨e.symm y.val, by
    rcases y.property with ⟨x, hx, hxy⟩; rw [← hxy]; exact (e.symm_apply_apply x).symm ▸ hx⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_mul' x₁ x₂ := Subtype.ext (map_mul e x₁.val x₂.val)
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _

private def topContinuousMulEquiv (G : Type*) [Group G] [TopologicalSpace G] :
    (⊤ : Subgroup G) ≃ₜ* G :=
  { toFun := Subtype.val, invFun := fun x ↦ ⟨x, trivial⟩, left_inv := fun _ ↦ Subtype.ext rfl,
    right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
    continuous_toFun := continuous_subtypeVal, continuous_invFun := continuous_id.subtype_mk _ }

private def subgroupOfContinuousMulEquivOfLe {G : Type*} [Group G] [TopologicalSpace G]
    {A B : Subgroup G} (h : A ≤ B) : (A.subgroupOf B) ≃ₜ* A :=
  { toFun := fun x ↦ ⟨x.val.val, x.property⟩, invFun := fun a ↦ ⟨⟨a.val, h a.property⟩, a.property⟩,
    left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl,
    map_mul' := fun _ _ ↦ Subtype.ext rfl,
    continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _,
    continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }

private def quotientKerContinuousMulEquivOfSection {A B : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group B] [TopologicalSpace B] (f : A →* B) (hf : Continuous f)
    (s : B →* A) (hs : Continuous s) (hsec : ∀ b : B, f (s b) = b) : (A ⧸ f.ker) ≃ₜ* B where
  toFun := QuotientGroup.lift f.ker f fun _ h ↦ h
  invFun b := QuotientGroup.mk (s b)
  left_inv q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact QuotientGroup.eq.mpr (by simp [MonoidHom.mem_ker, hsec])
  right_inv := hsec
  map_mul' := map_mul (QuotientGroup.lift f.ker f fun _ h ↦ h)
  continuous_toFun := QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hf
  continuous_invFun := continuous_quotient_mk'.comp hs

private theorem connectedSpace_ker_of_section {A B : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [ConnectedSpace A] [Group B] [TopologicalSpace B] (f : A →* B)
    (hf : Continuous f) (s : B →* A) (hs : Continuous s) (hsec : ∀ b : B, f (s b) = b) :
    ConnectedSpace f.ker := by
  let r : A → f.ker := fun q ↦ ⟨q * (s (f q))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hsec, mul_inv_cancel]⟩
  have hr_surj : Function.Surjective r := fun ⟨a, ha⟩ ↦
    ⟨a, Subtype.ext (by simp [r, MonoidHom.mem_ker.mp ha])⟩
  exact hr_surj.connectedSpace
    ((continuous_id.mul (continuous_inv.comp (hs.comp hf))).subtype_mk _)

/-- Intrinsic maximal-compact smooth dimension of `G`. -/
noncomputable def maxCompactDim (G : Type*) [Group G] [TopologicalSpace G] : ℕ :=
  sSup { d : ℕ | ∃ K : Subgroup G, K.IsMaximalCompact ∧ d = lieDim K }

/-- Definitional equation for `TopologicalGroup.maxCompactDim`. -/
theorem maxCompactDim_def (G : Type*) [Group G] [TopologicalSpace G] :
    maxCompactDim G = sSup { d : ℕ | ∃ K : Subgroup G, K.IsMaximalCompact ∧ d = lieDim K } := by
  unfold maxCompactDim; rfl

/-- Topological group isomorphisms preserve `maxCompactDim`. -/
theorem maxCompactDim_congr {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (e : G ≃ₜ* H) : maxCompactDim G = maxCompactDim H := by
  rw [maxCompactDim_def, maxCompactDim_def]; congr 1; ext d; refine ⟨?_, ?_⟩
  · rintro ⟨K, hK, rfl⟩
    exact ⟨K.map e.toMulEquiv.toMonoidHom, hK.map_continuousMulEquiv e,
      lieDim_congr (subgroupMapContinuousMulEquiv K e)⟩
  · rintro ⟨L, hL, rfl⟩
    exact ⟨L.map e.symm.toMulEquiv.toMonoidHom, hL.map_continuousMulEquiv e.symm,
      lieDim_congr (subgroupMapContinuousMulEquiv L e.symm)⟩

/-- For a compact group `G`, `maxCompactDim G = lieDim G`. -/
theorem maxCompactDim_of_compactSpace (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] : maxCompactDim G = lieDim G := by
  rw [maxCompactDim_def]
  have hset : { d : ℕ | ∃ K : Subgroup G, K.IsMaximalCompact ∧ d = lieDim K } = {lieDim G} := by
    ext d; simp only [mem_ofPred_eq, Subgroup.isMaximalCompact_iff_eq_top_of_compactSpace,
      exists_eq_left, Set.mem_singleton_iff, lieDim_congr (topContinuousMulEquiv G)]
  rw [hset, csSup_singleton]

/-- The unit circle has `maxCompactDim Circle = 1`. -/
@[simp] theorem maxCompactDim_circle : maxCompactDim Circle = 1 := by
  rw [maxCompactDim_of_compactSpace, lieDim_circle]

/-- Every subsingleton group has `maxCompactDim G = 0`. -/
theorem maxCompactDim_subsingleton (G : Type*) [Group G] [TopologicalSpace G] [Subsingleton G] :
    maxCompactDim G = 0 := by rw [maxCompactDim_of_compactSpace, lieDim_subsingleton]

private theorem maxCompactDim_eq_zero_of_bot {G : Type*} [Group G] [TopologicalSpace G]
    (h : ∀ K : Subgroup G, K.IsMaximalCompact ↔ K = ⊥) : maxCompactDim G = 0 := by
  rw [maxCompactDim_def]
  have hset : { d : ℕ | ∃ K : Subgroup G, K.IsMaximalCompact ∧ d = lieDim K } = {0} := by
    ext d; refine ⟨?_, fun hd ↦ ⟨⊥, (h ⊥).mpr rfl, hd.trans lieDim_subsingleton.symm⟩⟩
    rintro ⟨K, hK, rfl⟩; obtain rfl := (h K).mp hK; exact lieDim_subsingleton
  rw [hset, csSup_singleton]

/-- In `Multiplicative ℝ`, `⊥` is the unique maximal compact subgroup. -/
theorem isMaximalCompact_multiplicative_real_iff {K : Subgroup (Multiplicative ℝ)} :
    K.IsMaximalCompact ↔ K = ⊥ := by
  have hcpt : ∀ L : Subgroup (Multiplicative ℝ),
      IsCompact (L : Set (Multiplicative ℝ)) ↔ L = ⊥ := fun L ↦ by
    refine ⟨fun hL ↦ ?_, fun h ↦ by rw [h, Subgroup.coe_bot]; exact isCompact_singleton⟩
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
      (hL.image continuous_toAdd).isBounded
    ext x; simp only [Subgroup.mem_bot]; refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ L.one_mem⟩
    by_contra hx1
    have ha_pos : 0 < ‖Multiplicative.toAdd x‖ :=
      norm_pos_iff.mpr fun h ↦ hx1 (Multiplicative.toAdd.injective h)
    obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖Multiplicative.toAdd x‖)
    have hle : ‖Multiplicative.toAdd (x ^ n)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨x ^ n, L.pow_mem hx n, rfl⟩
    rw [toAdd_pow, nsmul_eq_mul, norm_mul, Real.norm_natCast] at hle
    linarith [(div_lt_iff₀ ha_pos).mp hn]
  exact ⟨fun hK ↦ (hcpt K).mp hK.isCompact, fun h ↦ h ▸ Subgroup.isMaximalCompact_iff.mpr
    ⟨(hcpt ⊥).mpr rfl, fun K' hK' _ ↦ ((hcpt K').mp hK').symm⟩⟩

/-- `Multiplicative ℝ` has maximal-compact dimension `0`. -/
@[simp] theorem maxCompactDim_multiplicative_real : maxCompactDim (Multiplicative ℝ) = 0 :=
  maxCompactDim_eq_zero_of_bot fun _ ↦ isMaximalCompact_multiplicative_real_iff

/-- In discrete `Multiplicative ℤ`, `⊥` is the unique maximal compact subgroup. -/
theorem isMaximalCompact_multiplicative_int_iff {K : Subgroup (Multiplicative ℤ)} :
    K.IsMaximalCompact ↔ K = ⊥ := by
  have hcpt : ∀ L : Subgroup (Multiplicative ℤ),
      IsCompact (L : Set (Multiplicative ℤ)) ↔ L = ⊥ := fun L ↦ by
    refine ⟨fun hL ↦ ?_, fun h ↦ by rw [h, Subgroup.coe_bot]; exact isCompact_singleton⟩
    have _ : Finite L := hL.finite_of_discrete.to_subtype
    ext x; simp only [Subgroup.mem_bot]; refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ L.one_mem⟩
    obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨x, hx⟩ : L) ^ k)
    have hadd : (m : ℤ) * Multiplicative.toAdd x = (n : ℤ) * Multiplicative.toAdd x := by
      simpa [toAdd_pow, zsmul_eq_mul] using congrArg (Multiplicative.toAdd ∘ Subtype.val) heq
    rcases mul_eq_zero.mp (show ((m : ℤ) - (n : ℤ)) * Multiplicative.toAdd x = 0 by
        rw [sub_mul, sub_eq_zero]; exact hadd) with hmn0 | hx0
    · exact False.elim (hmn (Int.ofNat.inj (sub_eq_zero.mp hmn0)))
    · exact Multiplicative.toAdd.injective hx0
  exact ⟨fun hK ↦ (hcpt K).mp hK.isCompact, fun h ↦ h ▸ Subgroup.isMaximalCompact_iff.mpr
    ⟨(hcpt ⊥).mpr rfl, fun K' hK' _ ↦ ((hcpt K').mp hK').symm⟩⟩

/-- Discrete `Multiplicative ℤ` has maximal-compact dimension `0`. -/
@[simp] theorem maxCompactDim_multiplicative_int : maxCompactDim (Multiplicative ℤ) = 0 :=
  maxCompactDim_eq_zero_of_bot fun _ ↦ isMaximalCompact_multiplicative_int_iff

/-- The closed normal discrete integer subgroup `ℤ ≤ ℝ` inside `Multiplicative ℝ`. -/
def intSubgroupReal : Subgroup (Multiplicative ℝ) where
  carrier := { x | ∃ n : ℤ, Multiplicative.toAdd x = n }
  mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by rw [toAdd_mul, hm, hn, Int.cast_add]⟩
  one_mem' := ⟨0, by simp⟩
  inv_mem' := fun ⟨m, hm⟩ ↦ ⟨-m, by rw [toAdd_inv, hm, Int.cast_neg]⟩

/-- Membership characterization for `TopologicalGroup.intSubgroupReal`. -/
@[simp, grind =] theorem mem_intSubgroupReal_iff {x : Multiplicative ℝ} :
    x ∈ intSubgroupReal ↔ ∃ n : ℤ, Multiplicative.toAdd x = n := by
  unfold intSubgroupReal; rfl

/-- `TopologicalGroup.intSubgroupReal` is closed in `Multiplicative ℝ`. -/
theorem isClosed_intSubgroupReal : IsClosed (intSubgroupReal : Set (Multiplicative ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx
  let r := Multiplicative.toAdd x
  have hr_gt : (⌊r⌋ : ℝ) < r := lt_of_le_of_ne (Int.floor_le r) fun h ↦
    hx (mem_intSubgroupReal_iff.mpr ⟨⌊r⌋, h.symm⟩)
  refine mem_of_superset ((isOpen_Ioo.preimage continuous_toAdd).mem_nhds
    ⟨hr_gt, Int.lt_floor_add_one r⟩) fun y hy hyZ ↦ ?_
  obtain ⟨n, hn⟩ := mem_intSubgroupReal_iff.mp hyZ
  have h1 : ⌊r⌋ < n := by exact_mod_cast (hn ▸ hy.1 : (⌊r⌋ : ℝ) < (n : ℝ))
  have h2 : n < ⌊r⌋ + 1 := by
    exact_mod_cast (by push_cast; exact hn ▸ hy.2 : (n : ℝ) < ((⌊r⌋ + 1 : ℤ) : ℝ))
  omega

/-- `TopologicalGroup.intSubgroupReal` carries the discrete subtype topology. -/
instance instDiscreteTopologyIntSubgroupReal : DiscreteTopology intSubgroupReal := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  have heq : (Subtype.val ⁻¹' (Multiplicative.toAdd ⁻¹' Metric.ball (0 : ℝ) 1) :
      Set intSubgroupReal) = {(1 : intSubgroupReal)} := by
    ext ⟨x, hmem⟩; obtain ⟨n, hn⟩ := mem_intSubgroupReal_iff.mp hmem
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, hn, Real.norm_eq_abs,
      Set.mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one]
    refine ⟨fun hlt ↦ Multiplicative.toAdd.injective ?_, fun hx1 ↦ ?_⟩
    · obtain ⟨_, _⟩ := abs_lt.mp (show |n| < 1 by exact_mod_cast hlt)
      have hn0 : n = 0 := by omega
      simp [hn, hn0]
    · have : (n : ℝ) = 0 := by simpa [hx1] using hn.symm
      simp [this]
  exact heq ▸ (Metric.isOpen_ball.preimage continuous_toAdd).preimage continuous_subtypeVal

/-- `intSubgroupReal` is isomorphic as a topological group to `Multiplicative ℤ`. -/
theorem nonempty_intSubgroupReal_continuousMulEquiv_int :
    Nonempty (intSubgroupReal ≃ₜ* Multiplicative ℤ) :=
  ⟨{ toFun := fun x ↦ Multiplicative.ofAdd ⌊Multiplicative.toAdd x.val⌋
     invFun := fun m ↦
       let k : ℤ := Multiplicative.toAdd m
       ⟨Multiplicative.ofAdd (k : ℝ), mem_intSubgroupReal_iff.mpr ⟨k, rfl⟩⟩
     left_inv := fun ⟨_, hx⟩ ↦ by
       obtain ⟨n, hn⟩ := mem_intSubgroupReal_iff.mp hx
       ext; apply Multiplicative.toAdd.injective; simp [hn]
     right_inv := fun _ ↦ by apply Multiplicative.toAdd.injective; simp
     map_mul' := fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by
       obtain ⟨m, hm⟩ := mem_intSubgroupReal_iff.mp ha
       obtain ⟨n, hn⟩ := mem_intSubgroupReal_iff.mp hb; simp [toAdd_mul, hm, hn, ← ofAdd_add]
     continuous_toFun := continuous_of_discreteTopology
     continuous_invFun := continuous_of_discreteTopology }⟩

/-- `Multiplicative ℝ ⧸ intSubgroupReal` is isomorphic as a topological group to `Circle`. -/
theorem nonempty_quotient_intSubgroupReal_continuousMulEquiv_circle :
    Nonempty ((Multiplicative ℝ ⧸ intSubgroupReal) ≃ₜ* Circle) := by
  have hQ_lie := IsFiniteDimRealLieGroup.quotient_normal
    isFiniteDimRealLieGroup_multiplicative_real intSubgroupReal isClosed_intSubgroupReal
  have hdim_Q : lieDim (Multiplicative ℝ ⧸ intSubgroupReal) = 1 := by
    have h := lieDim_eq_add_quotient isFiniteDimRealLieGroup_multiplicative_real intSubgroupReal
      isClosed_intSubgroupReal
    rw [lieDim_multiplicative_real, lieDim_of_discreteTopology, zero_add] at h; exact h.symm
  have _ : ConnectedSpace (Multiplicative ℝ) :=
    Multiplicative.ofAdd.surjective.connectedSpace continuous_ofAdd
  have _ : ConnectedSpace (Multiplicative ℝ ⧸ intSubgroupReal) :=
    (QuotientGroup.mk'_surjective intSubgroupReal).connectedSpace continuous_quotient_mk'
  have _ : CompactSpace (Multiplicative ℝ ⧸ intSubgroupReal) := by
    have hcov : Set.univ ⊆ (QuotientGroup.mk' intSubgroupReal ∘ Multiplicative.ofAdd) ''
        Set.Icc (0 : ℝ) 1 := fun y _ ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y; let r := Multiplicative.toAdd x
      refine ⟨r - ⌊r⌋, ⟨sub_nonneg.mpr (Int.floor_le r), by linarith [Int.lt_floor_add_one r]⟩,
        QuotientGroup.eq.mpr (mem_intSubgroupReal_iff.mpr ⟨⌊r⌋, ?_⟩)⟩
      change -(r - ↑⌊r⌋) + r = ↑⌊r⌋; ring
    exact isCompact_univ_iff.mp ((isCompact_Icc.image
      (continuous_quotient_mk'.comp continuous_ofAdd)).of_isClosed_subset isClosed_univ hcov)
  exact nonempty_continuousMulEquiv_circle_of_lieDim_eq_one_of_compactSpace hQ_lie hdim_Q

/-- **Sharpness of connectedness of `H ◁ G` for `maxCompactDim` additivity**. -/
theorem maxCompactDim_intSubgroupReal_counterexample :
    maxCompactDim (Multiplicative ℝ) ≠
      maxCompactDim intSubgroupReal + maxCompactDim (Multiplicative ℝ ⧸ intSubgroupReal) := by
  obtain ⟨eZ⟩ := nonempty_intSubgroupReal_continuousMulEquiv_int
  obtain ⟨eS⟩ := nonempty_quotient_intSubgroupReal_continuousMulEquiv_circle
  rw [maxCompactDim_multiplicative_real, maxCompactDim_congr eZ, maxCompactDim_multiplicative_int,
    maxCompactDim_congr eS, maxCompactDim_circle]; decide

/-- The image of `⊥` in `Multiplicative ℝ ⧸ intSubgroupReal` is not maximal compact. -/
theorem not_isMaximalCompact_map_bot_intSubgroupReal :
    ¬ ((⊥ : Subgroup (Multiplicative ℝ)).map
      (QuotientGroup.mk' intSubgroupReal)).IsMaximalCompact := by
  obtain ⟨eS⟩ := nonempty_quotient_intSubgroupReal_continuousMulEquiv_circle
  have _ : CompactSpace (Multiplicative ℝ ⧸ intSubgroupReal) := eS.symm.toHomeomorph.compactSpace
  rw [Subgroup.map_bot, Subgroup.isMaximalCompact_iff_eq_top_of_compactSpace]; intro hbot_top
  have _ : Subsingleton (Multiplicative ℝ ⧸ intSubgroupReal) := ⟨fun a b ↦
    (Subgroup.mem_bot.mp (hbot_top.symm ▸ Subgroup.mem_top a)).trans
      (Subgroup.mem_bot.mp (hbot_top.symm ▸ Subgroup.mem_top b)).symm⟩
  have h0 : lieDim Circle = 0 := lieDim_congr eS ▸ lieDim_subsingleton
  have h1 : lieDim Circle = 1 := lieDim_circle; omega

/-- The *connected solvable radical* of `G`. -/
def lieRadical (G : Type*) [Group G] [TopologicalSpace G] : Subgroup G :=
  sSup { N : Subgroup G | N.IsConnSolvableClosedNormal }

/-- Definitional equation for `TopologicalGroup.lieRadical`. -/
theorem lieRadical_def (G : Type*) [Group G] [TopologicalSpace G] :
    lieRadical G = sSup { N : Subgroup G | N.IsConnSolvableClosedNormal } := by
  unfold lieRadical; rfl

/-- `lieRadical G` is a normal subgroup of `G`. -/
instance lieRadical_normal (G : Type*) [Group G] [TopologicalSpace G] :
    (lieRadical G).Normal where
  conj_mem _ hx g := (show lieRadical G ≤ (lieRadical G).comap (MulAut.conj g).toMonoidHom from
    lieRadical_def G ▸ sSup_le fun _ hN y hy ↦
      le_sSup hN ((Subgroup.isConnSolvableClosedNormal_iff.mp hN).1.conj_mem y hy g)) hx

/-- Every connected solvable closed normal subgroup of `G` lies in `lieRadical G`. -/
theorem le_lieRadical {G : Type*} [Group G] [TopologicalSpace G] {N : Subgroup G}
    (hN : N.IsConnSolvableClosedNormal) : N ≤ lieRadical G := lieRadical_def G ▸ le_sSup hN

/-- Uniqueness of `lieRadical G` as the greatest connected solvable closed normal subgroup. -/
theorem lieRadical_eq_of_isGreatest {G : Type*} [Group G] [TopologicalSpace G] {R : Subgroup G}
    (hR : R.IsConnSolvableClosedNormal)
    (hmax : ∀ N : Subgroup G, N.IsConnSolvableClosedNormal → N ≤ R) : lieRadical G = R :=
  le_antisymm (lieRadical_def G ▸ sSup_le hmax) (le_lieRadical hR)

/-- For finite-dimensional real Lie `G`, `lieRadical G` is normal, closed, preconnected, and
solvable. -/
theorem isConnSolvableClosedNormal_lieRadical {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) : (lieRadical G).IsConnSolvableClosedNormal := by
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2; let _ := cs; have _ : IsTopologicalGroup G := hLie.isTopologicalGroup
  have hG' : IsFiniteDimRealLieGroup G := ⟨hT2, d, cs, hLie⟩
  let S : Set ℕ := { k : ℕ | ∃ N : Subgroup G, N.IsConnSolvableClosedNormal ∧ k = lieDim N }
  have hbot : (⊥ : Subgroup G).IsConnSolvableClosedNormal :=
    Subgroup.isConnSolvableClosedNormal_iff.mpr ⟨inferInstance, by rw [Subgroup.coe_bot]; exact
      isClosed_singleton, by rw [Subgroup.coe_bot]; exact isPreconnected_singleton, inferInstance⟩
  have hne : S.Nonempty := ⟨lieDim (⊥ : Subgroup G), ⊥, hbot, rfl⟩
  have hbdd : BddAbove S := ⟨lieDim G, fun _ ⟨_, hN, h⟩ ↦
    h ▸ lieDim_subgroup_le hG' (Subgroup.isConnSolvableClosedNormal_iff.mp hN).2.1⟩
  obtain ⟨R₀, hR₀, hd_max⟩ := Nat.sSup_mem hne hbdd
  have hR₀_max : ∀ N : Subgroup G, N.IsConnSolvableClosedNormal → N ≤ R₀ := fun N hN x hx ↦ by
    let M : Subgroup G := (R₀ ⊔ N).topologicalClosure
    have hM : M.IsConnSolvableClosedNormal := hR₀.sup_topologicalClosure hN
    have hM_lie := hG'.isClosed_subgroup (Subgroup.isConnSolvableClosedNormal_iff.mp hM).2.1
    have _ : ConnectedSpace M := hM.connectedSpace
    have hR₀M_le : R₀ ≤ M := le_sup_left.trans (Subgroup.le_topologicalClosure (R₀ ⊔ N))
    have hR₀M_closed : IsClosed ((R₀.subgroupOf M) : Set M) :=
      (Subgroup.isConnSolvableClosedNormal_iff.mp hR₀).2.1.preimage continuous_subtypeVal
    have htop : R₀.subgroupOf M = ⊤ := eq_top_of_isClosed_connected_lieDim_eq hM_lie hR₀M_closed
      (le_antisymm (lieDim_subgroup_le hM_lie hR₀M_closed)
        ((hd_max ▸ le_csSup hbdd ⟨M, hM, rfl⟩).trans
          (lieDim_congr (subgroupOfContinuousMulEquivOfLe hR₀M_le)).symm.le))
    have hxM : (⟨x, le_sup_right.trans (Subgroup.le_topologicalClosure _) hx⟩ : M) ∈
        R₀.subgroupOf M := htop.symm ▸ Subgroup.mem_top _
    exact hxM
  rwa [lieRadical_eq_of_isGreatest hR₀ hR₀_max]

/-- In a finite-dimensional real Lie group `G`, `lieRadical G` is closed. -/
theorem isClosed_lieRadical {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) : IsClosed (lieRadical G : Set G) :=
  (Subgroup.isConnSolvableClosedNormal_iff.mp (isConnSolvableClosedNormal_lieRadical hG)).2.1

/-- In a finite-dimensional real Lie group `G`, `lieRadical G` is connected. -/
theorem connectedSpace_lieRadical {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) : ConnectedSpace (lieRadical G) :=
  (isConnSolvableClosedNormal_lieRadical hG).connectedSpace

/-- In a finite-dimensional real Lie group `G`, `lieRadical G` is solvable. -/
theorem isSolvable_lieRadical {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) : Group.IsSolvable (lieRadical G) :=
  (Subgroup.isConnSolvableClosedNormal_iff.mp (isConnSolvableClosedNormal_lieRadical hG)).2.2.2

private theorem isConnSolvableClosedNormal_map_equiv {A B : Type*} [Group A]
    [TopologicalSpace A] [Group B] [TopologicalSpace B] (f : A ≃ₜ* B) {N : Subgroup A}
    (hN : N.IsConnSolvableClosedNormal) :
    (N.map f.toMulEquiv.toMonoidHom).IsConnSolvableClosedNormal := by
  obtain ⟨hNn, hNcl, hNpre, hNsolv⟩ := Subgroup.isConnSolvableClosedNormal_iff.mp hN
  have _ := hNn; have _ := hNsolv; let ef := subgroupMapContinuousMulEquiv N f
  exact Subgroup.isConnSolvableClosedNormal_iff.mpr
    ⟨hNn.map f.toMulEquiv.toMonoidHom f.surjective,
      by rw [Subgroup.coe_map]; exact f.toHomeomorph.isClosedMap _ hNcl,
      by rw [Subgroup.coe_map]; exact hNpre.image _ f.continuous.continuousOn,
      Group.isSolvable_of_surjective (f := ef.toMulEquiv.toMonoidHom) ef.surjective⟩

/-- Topological group isomorphisms transport `lieRadical G` to `lieRadical H`. -/
theorem lieRadical_map_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    (lieRadical G).map e.toMulEquiv.toMonoidHom = lieRadical H := by
  refine le_antisymm ?_ (lieRadical_def H ▸ sSup_le fun _ hM y hy ↦
    ⟨e.symm y, le_lieRadical (isConnSolvableClosedNormal_map_equiv e.symm hM) ⟨y, hy, rfl⟩,
      e.apply_symm_apply y⟩)
  rw [Subgroup.map_le_iff_le_comap, lieRadical_def]
  refine sSup_le fun N hN ↦ ?_
  rw [← Subgroup.map_le_iff_le_comap]
  exact le_lieRadical (isConnSolvableClosedNormal_map_equiv e hN)

/-- For a connected finite-dimensional real Lie group `G`, `lieRadical G = ⊤` iff `G` is
solvable. -/
theorem lieRadical_eq_top_iff_isSolvable {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] :
    lieRadical G = ⊤ ↔ Group.IsSolvable G := by
  let eTop := topContinuousMulEquiv G
  refine ⟨fun htop ↦ ?_, fun _ ↦ top_unique (le_lieRadical
    (Subgroup.isConnSolvableClosedNormal_iff.mpr
      ⟨inferInstance, isClosed_univ, by simpa using isPreconnected_univ, inferInstance⟩))⟩
  have _ := isSolvable_lieRadical hG
  have _ : Group.IsSolvable (⊤ : Subgroup G) := htop ▸ inferInstance
  exact Group.isSolvable_of_surjective (f := eTop.toMulEquiv.toMonoidHom) eTop.surjective

private theorem connectedSpace_comap_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {D : Subgroup G} [D.Normal] [ConnectedSpace D]
    {A : Subgroup (G ⧸ D)} [ConnectedSpace A] :
    ConnectedSpace (A.comap (QuotientGroup.mk' D)) := by
  let π := QuotientGroup.mk' D; let N := A.comap π
  have hDN : D ≤ N := fun x hx ↦ by
    change π x ∈ A; rw [MonoidHom.mem_ker.mp (by rwa [QuotientGroup.ker_mk'])]; exact A.one_mem
  have _ : PreconnectedSpace (D.subgroupOf N) :=
    ((subgroupOfContinuousMulEquivOfLe hDN).symm.surjective.connectedSpace
      (subgroupOfContinuousMulEquivOfLe hDN).symm.continuous).toPreconnectedSpace
  let φ : N → A := fun x ↦ ⟨π x.val, x.property⟩
  have hφ_cont : Continuous φ :=
    (continuous_quotient_mk'.comp continuous_subtypeVal).subtype_mk _
  have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y; exact ⟨⟨g, hy⟩, rfl⟩
  have hφ_open : IsOpenMap φ := fun W hW ↦ by
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
    have himg : φ '' (Subtype.val ⁻¹' V) = Subtype.val ⁻¹' (π '' V) := by
      ext ⟨y, hy⟩; refine ⟨fun ⟨⟨g, _⟩, hgV, hgy⟩ ↦ ⟨g, hgV, congrArg Subtype.val hgy⟩,
        fun ⟨g, hgV, hgy⟩ ↦ ⟨⟨g, by change π g ∈ A; rw [hgy]; exact hy⟩, hgV, Subtype.ext hgy⟩⟩
    rw [himg]
    exact (QuotientGroup.isOpenQuotientMap_mk.isOpenMap V hV).preimage continuous_subtypeVal
  let q : N → N ⧸ D.subgroupOf N := QuotientGroup.mk
  have hker : ∀ x₁ x₂ : N, φ x₁ = φ x₂ → q x₁ = q x₂ := fun x₁ x₂ h ↦ by
    refine QuotientGroup.eq.mpr ?_; change x₁.val⁻¹ * x₂.val ∈ D
    have hmk : π x₁.val = π x₂.val := congrArg Subtype.val h
    rw [← QuotientGroup.ker_mk' D, MonoidHom.mem_ker, map_mul, map_inv, hmk, inv_mul_cancel]
  let ψ : A → N ⧸ D.subgroupOf N := fun a ↦ q (Classical.choose (hφ_surj a))
  have hψ_comp : ψ ∘ φ = q := funext fun x ↦ hker _ x (Classical.choose_spec (hφ_surj (φ x)))
  have hψ_cont : Continuous ψ :=
    (hφ_open.isQuotientMap hφ_cont hφ_surj).continuous_iff.mpr (hψ_comp ▸ continuous_quotient_mk')
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z; exact ⟨φ x, congrFun hψ_comp x⟩
  have _ : PreconnectedSpace (N ⧸ D.subgroupOf N) :=
    (hψ_surj.connectedSpace hψ_cont).toPreconnectedSpace
  exact Subgroup.connectedSpace_of_quotient (D.subgroupOf N)

/-- The quotient `G ⧸ lieRadical G` has trivial connected solvable radical. -/
theorem lieRadical_quotient_lieRadical_eq_bot {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) : lieRadical (G ⧸ lieRadical G) = ⊥ := by
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2; let _ := cs; have _ : IsTopologicalGroup G := hLie.isTopologicalGroup
  have hG' : IsFiniteDimRealLieGroup G := ⟨hT2, d, cs, hLie⟩
  let R := lieRadical G
  have _ := connectedSpace_lieRadical hG'; have _ := isSolvable_lieRadical hG'
  have hQ_lie := IsFiniteDimRealLieGroup.quotient_normal hG' R (isClosed_lieRadical hG')
  let R' := lieRadical (G ⧸ R)
  have _ := connectedSpace_lieRadical hQ_lie; have _ := isSolvable_lieRadical hQ_lie
  let π := QuotientGroup.mk' R; let N := R'.comap π
  have hRN : R ≤ N := fun x hx ↦ by
    change π x ∈ R'; rw [MonoidHom.mem_ker.mp (by rwa [QuotientGroup.ker_mk'])]; exact R'.one_mem
  have hN_conn : ConnectedSpace N := connectedSpace_comap_quotient (D := R) (A := R')
  let φ : N →* R' :=
    { toFun := fun x ↦ ⟨π x.val, x.property⟩, map_one' := Subtype.ext (map_one π),
      map_mul' := fun a b ↦ Subtype.ext (map_mul π a.val b.val) }
  let eRN := (subgroupOfContinuousMulEquivOfLe hRN).symm
  have _ : Group.IsSolvable (R.subgroupOf N) :=
    Group.isSolvable_of_surjective (f := eRN.toMulEquiv.toMonoidHom) eRN.surjective
  have hN_solv : Group.IsSolvable N :=
    Group.isSolvable_of_ker_le_range (R.subgroupOf N).subtype φ fun x hx ↦ by
      have hxR : x.val ∈ R := by
        rw [← QuotientGroup.ker_mk' R, MonoidHom.mem_ker]
        exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
      exact ⟨⟨x, hxR⟩, rfl⟩
  have hN_norm : N.Normal := ⟨fun x hx g ↦ by
    change π (g * x * g⁻¹) ∈ R'; rw [map_mul, map_mul, map_inv]
    exact (inferInstance : R'.Normal).conj_mem (π x) hx (π g)⟩
  have hN_le : N ≤ R := le_lieRadical (Subgroup.isConnSolvableClosedNormal_iff.mpr
    ⟨hN_norm, (isClosed_lieRadical hQ_lie).preimage continuous_quotient_mk',
      isPreconnected_iff_preconnectedSpace.mpr hN_conn.toPreconnectedSpace, hN_solv⟩)
  ext y; simp only [Subgroup.mem_bot]; refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ R'.one_mem⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y; change π g = 1
  exact MonoidHom.mem_ker.mp (by rw [QuotientGroup.ker_mk']; exact hN_le hy)

private theorem isPreconnected_commutator {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] :
    IsPreconnected ((commutator G : Subgroup G) : Set G) := by
  let C := Subgroup.connectedComponentOfOne (commutator G)
  have hle : Subgroup.closure (commutatorSet G) ≤ C.map (commutator G).subtype := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    let fy : G → commutator G := fun g ↦
      ⟨⁅g, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top y)⟩
    have hc : Continuous fun g : G ↦ ⁅g, y⁆ := by simp only [commutatorElement_def]; fun_prop
    have hfy : Continuous fy := hc.subtype_mk _
    have h1 : (1 : commutator G) ∈ range fy := ⟨1, Subtype.ext (by simp [fy])⟩
    exact ⟨fy x, Subgroup.mem_connectedComponentOfOne_iff.mpr
      ((isPreconnected_range hfy).subset_connectedComponent h1 ⟨x, rfl⟩), rfl⟩
  refine isPreconnected_iff_preconnectedSpace.mpr ⟨?_⟩
  have huniv : (univ : Set (commutator G)) = connectedComponent (1 : commutator G) :=
    (eq_univ_of_forall fun k : commutator G ↦ by
      have hk_cl : (k : G) ∈ Subgroup.closure (commutatorSet G) := by
        rw [← commutator_eq_closure G]; exact k.property
      rcases hle hk_cl with ⟨c, hc, hck⟩
      have hceqk : c = k := Subtype.ext hck
      exact hceqk ▸ Subgroup.mem_connectedComponentOfOne_iff.mp hc).symm
  rw [huniv]; exact isPreconnected_connectedComponent

private theorem exists_closed_connected_codim_one_of_comm {Q : Type*} [Group Q]
    [IsMulCommutative Q] [TopologicalSpace Q] (hQ : IsFiniteDimRealLieGroup Q) [ConnectedSpace Q]
    (hm : 1 ≤ lieDim Q) :
    ∃ A₁ : Subgroup Q, A₁.Normal ∧ IsClosed (A₁ : Set Q) ∧ ConnectedSpace A₁ ∧
      lieDim (Q ⧸ A₁) = 1 := by
  let m := lieDim Q; obtain ⟨csQ, hLieQ⟩ := hQ.exists_hasSmoothRealLieStructure_lieDim
  let _ := csQ; have _ : T2Space Q := hQ.1
  have _ : LieGroup (𝓡 m) ∞ Q := (hasSmoothRealLieStructure_iff m Q csQ).mp hLieQ
  have _ : IsTopologicalGroup Q := hLieQ.isTopologicalGroup
  by_cases hcomp : CompactSpace Q
  · obtain ⟨e⟩ := TauCeti.nonempty_continuousMulEquiv_pi_circle
      (E := EuclideanSpace ℝ (Fin m)) (I := 𝓡 m) (G := Q)
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by
      simp [finrank_euclideanSpace]
    let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := ⟨0, by omega⟩
    let π₀ : Q →* Circle := (Pi.evalMonoidHom (fun _ ↦ Circle) i₀).comp e.toMulEquiv.toMonoidHom
    have hπ₀_cont : Continuous π₀ := (continuous_apply i₀).comp e.continuous
    let σ₀ : Circle →* Q :=
      { toFun := fun z ↦ e.symm (fun _ ↦ z), map_one' := map_one e.symm,
        map_mul' := fun a b ↦ map_mul e.symm (fun _ ↦ a) (fun _ ↦ b) }
    have hσ₀_cont : Continuous σ₀ := e.symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)
    have hsec : ∀ z : Circle, π₀ (σ₀ z) = z := fun z ↦
      congrFun (e.apply_symm_apply (fun _ ↦ z)) i₀
    exact ⟨π₀.ker, inferInstance, isClosed_singleton.preimage hπ₀_cont,
      connectedSpace_ker_of_section π₀ hπ₀_cont σ₀ hσ₀_cont hsec, by
        rw [lieDim_congr (quotientKerContinuousMulEquivOfSection π₀ hπ₀_cont σ₀ hσ₀_cont hsec),
          lieDim_circle]⟩
  · let 𝔤 := LeftInvariantDerivation (𝓡 m) Q
    have _ : FiniteDimensional ℝ 𝔤 := finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓡 m) (n := ∞) (by simp) (1 : Q))
    let K : AddSubgroup 𝔤 := (TauCeti.lieExpAddMonoidHom (I := 𝓡 m) (G := Q)).ker
    let eqQ : (𝔤 ⧸ K) ≃ₜ+ Additive Q :=
      TauCeti.lieExpQuotientKerContinuousAddEquiv (I := 𝓡 m) (G := Q)
    let VK : Submodule ℝ 𝔤 := Submodule.span ℝ (K.toIntSubmodule : Set 𝔤)
    have hVK_ne_top : VK ≠ ⊤ := fun htop ↦ by
      have _ : IsZLattice ℝ K.toIntSubmodule := ⟨htop⟩
      have _ : CompactSpace (𝔤 ⧸ K) := inferInstance
      have _ : CompactSpace (Additive Q) := eqQ.toHomeomorph.compactSpace
      exact hcomp (Additive.toMul.surjective.compactSpace continuous_toMul)
    have hpos_quot : 0 < Module.finrank ℝ (𝔤 ⧸ VK) := by
      have hlt : Module.finrank ℝ VK < Module.finrank ℝ 𝔤 := by
        simpa [finrank_top] using
          Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hVK_ne_top)
      have hadd := Submodule.finrank_quotient_add_finrank VK; omega
    let b := Module.finBasis ℝ (𝔤 ⧸ VK)
    let j₀ : Fin (Module.finrank ℝ (𝔤 ⧸ VK)) := ⟨0, hpos_quot⟩
    let φ : 𝔤 →ₗ[ℝ] ℝ := (b.coord j₀).comp VK.mkQ; obtain ⟨v₀, hv₀⟩ := VK.mkQ_surjective (b j₀)
    have hφ_v₀ : φ v₀ = 1 := by simp [φ, hv₀]
    have hK_le : K ≤ φ.toAddMonoidHom.ker := fun x hx ↦ by
      simp [φ, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero VK).mpr (Submodule.subset_span hx)]
    let ψ_quot : (𝔤 ⧸ K) →+ ℝ := QuotientAddGroup.lift K φ.toAddMonoidHom hK_le
    have hψ_quot_cont : Continuous ψ_quot :=
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
        (LinearMap.continuous_of_finiteDimensional φ)
    let ψ : Q →* Multiplicative ℝ :=
      { toFun := fun q ↦ Multiplicative.ofAdd (ψ_quot (eqQ.symm (Additive.ofMul q))),
        map_one' := by simp,
        map_mul' := fun a b ↦ by rw [ofMul_mul, map_add, map_add, ofAdd_add] }
    have hψ_cont : Continuous ψ :=
      continuous_ofAdd.comp (hψ_quot_cont.comp (eqQ.symm.continuous.comp continuous_ofMul))
    let σ : Multiplicative ℝ →* Q :=
      { toFun := fun t ↦ Additive.toMul (eqQ (QuotientAddGroup.mk (Multiplicative.toAdd t • v₀))),
        map_one' := by simp,
        map_mul' := fun a b ↦ by
          rw [toAdd_mul, add_smul, QuotientAddGroup.mk_add, map_add, toMul_add] }
    have hσ_cont : Continuous σ := continuous_toMul.comp (eqQ.continuous.comp
      (QuotientAddGroup.continuous_mk.comp (continuous_toAdd.smul continuous_const)))
    have hsec : ∀ t : Multiplicative ℝ, ψ (σ t) = t := fun t ↦ by
      change Multiplicative.ofAdd (ψ_quot (eqQ.symm (Additive.ofMul
        (Additive.toMul (eqQ (QuotientAddGroup.mk (Multiplicative.toAdd t • v₀))))))) = t
      simp [ψ_quot, φ.map_smul, hφ_v₀]
    exact ⟨ψ.ker, inferInstance, isClosed_singleton.preimage hψ_cont,
      connectedSpace_ker_of_section ψ hψ_cont σ hσ_cont hsec, by
        rw [lieDim_congr (quotientKerContinuousMulEquivOfSection ψ hψ_cont σ hσ_cont hsec),
          lieDim_multiplicative_real]⟩

/-- **Codimension-one connected closed normal subgroup of a solvable Lie group**. -/
theorem exists_closed_normal_connected_codim_one_of_isSolvable {G : Type*} [Group G]
    [TopologicalSpace G] (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    [hsolv : Group.IsSolvable G] (hdim : 1 ≤ lieDim G) :
    ∃ (H : Subgroup G) (_ : H.Normal), IsClosed (H : Set G) ∧ ConnectedSpace H ∧
      Group.IsSolvable H ∧ IsMulCommutative (G ⧸ H) ∧ lieDim (G ⧸ H) = 1 ∧
      lieDim G = lieDim H + 1 := by
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2; let _ := cs; have _ : IsTopologicalGroup G := hLie.isTopologicalGroup
  have hG' : IsFiniteDimRealLieGroup G := ⟨hT2, d, cs, hLie⟩
  let D : Subgroup G := (commutator G).topologicalClosure
  have _ : D.Normal := Subgroup.is_normal_topologicalClosure (commutator G)
  have hD_closed : IsClosed (D : Set G) := Subgroup.isClosed_topologicalClosure (commutator G)
  have _ : ConnectedSpace D := @ConnectedSpace.mk D _ (isPreconnected_iff_preconnectedSpace.mp
    (by rw [Subgroup.topologicalClosure_coe]; exact isPreconnected_commutator.closure)) ⟨1⟩
  have hD_ne_top : D ≠ ⊤ := fun hD_top ↦ by
    have hall : ∀ k : ℕ, (Subgroup.derivedSeries G k).topologicalClosure = ⊤ := fun k ↦ by
      induction k with
      | zero =>
          rw [Subgroup.derivedSeries_zero]
          exact top_unique fun _ _ ↦ Subgroup.le_topologicalClosure ⊤ trivial
      | succ k ih =>
          rw [Subgroup.derivedSeries_succ]
          have h1 : commutator G ≤ ⁅(Subgroup.derivedSeries G k).topologicalClosure,
              (Subgroup.derivedSeries G k).topologicalClosure⁆ := ih ▸ le_rfl
          exact top_unique (hD_top ▸ Subgroup.topologicalClosure_minimal (commutator G)
            (h1.trans (Subgroup.commutator_topologicalClosure_le _ _))
            (Subgroup.isClosed_topologicalClosure _))
    obtain ⟨k, hk⟩ := hsolv
    have hbot_cl : (⊥ : Subgroup G).topologicalClosure = ⊥ := le_bot_iff.mp
      (Subgroup.topologicalClosure_minimal (⊥ : Subgroup G) le_rfl
        (by rw [Subgroup.coe_bot]; exact isClosed_singleton))
    have hbot_eq : (⊥ : Subgroup G) = ⊤ := hbot_cl ▸ hk ▸ hall k
    have _ : Subsingleton G := ⟨fun a b ↦
      (Subgroup.mem_bot.mp (hbot_eq.symm ▸ Subgroup.mem_top a)).trans
        (Subgroup.mem_bot.mp (hbot_eq.symm ▸ Subgroup.mem_top b)).symm⟩
    have h0 : lieDim G = 0 := lieDim_subsingleton; omega
  have hQ_lie := IsFiniteDimRealLieGroup.quotient_normal hG' D hD_closed
  have _ : ConnectedSpace (G ⧸ D) :=
    (QuotientGroup.mk'_surjective D).connectedSpace continuous_quotient_mk'
  have hm : 1 ≤ lieDim (G ⧸ D) := by
    have hdim_DQ := lieDim_eq_add_quotient hG' D hD_closed; by_contra hlt
    exact hD_ne_top (eq_top_of_isClosed_connected_lieDim_eq hG' hD_closed (by omega))
  let π := QuotientGroup.mk' D
  have _ : IsMulCommutative (G ⧸ D) := ⟨⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    refine commutatorElement_eq_one_iff_mul_comm.mp ?_; change ⁅π x, π y⁆ = 1
    rw [← map_commutatorElement, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact Subgroup.le_topologicalClosure (commutator G)
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))⟩⟩
  obtain ⟨A₁, hA₁_norm, _, hA₁_conn, hdim_QA₁⟩ :=
    exists_closed_connected_codim_one_of_comm hQ_lie hm
  let _ := hA₁_norm; let _ := hA₁_conn
  let qmap : G →* (G ⧸ D) ⧸ A₁ := (QuotientGroup.mk' A₁).comp π
  let H := qmap.ker; have hqmap_cont : Continuous qmap :=
    continuous_quotient_mk'.comp continuous_quotient_mk'
  have hH_closed : IsClosed (H : Set G) := isClosed_singleton.preimage hqmap_cont
  have hHeq : H = A₁.comap π := by
    ext x; change QuotientGroup.mk' A₁ (π x) = 1 ↔ π x ∈ A₁
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  have _ : ConnectedSpace H := hHeq ▸ connectedSpace_comap_quotient (D := D) (A := A₁)
  have _ : ConnectedSpace (G ⧸ H) :=
    (QuotientGroup.mk'_surjective H).connectedSpace continuous_quotient_mk'
  have hqmap_surj : Function.Surjective qmap :=
    QuotientGroup.mk_surjective.comp QuotientGroup.mk_surjective
  have hqmap_quot : IsQuotientMap qmap := (QuotientGroup.isOpenQuotientMap_mk.isOpenMap.comp
    QuotientGroup.isOpenQuotientMap_mk.isOpenMap).isQuotientMap hqmap_cont hqmap_surj
  let eqGH : (G ⧸ H) ≃ₜ* ((G ⧸ D) ⧸ A₁) :=
    { QuotientGroup.quotientKerEquivOfSurjective qmap hqmap_surj with
      continuous_toFun :=
        QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hqmap_cont
      continuous_invFun := hqmap_quot.continuous_iff.mpr ((show
        (QuotientGroup.quotientKerEquivOfSurjective qmap hqmap_surj).symm ∘ qmap =
          QuotientGroup.mk' H from funext fun _ ↦
            (QuotientGroup.quotientKerEquivOfSurjective qmap hqmap_surj).injective
              ((MulEquiv.apply_symm_apply _ _).trans rfl)) ▸ continuous_quotient_mk') }
  have hGH_lie := IsFiniteDimRealLieGroup.quotient_normal hG' H hH_closed
  have hdim_GH : lieDim (G ⧸ H) = 1 := by rw [lieDim_congr eqGH, hdim_QA₁]
  exact ⟨H, inferInstance, hH_closed, inferInstance, inferInstance,
    isMulCommutative_of_lieDim_le_one_of_connected hGH_lie hdim_GH.le, hdim_GH,
    by rw [lieDim_eq_add_quotient hG' H hH_closed, hdim_GH]⟩

end TopologicalGroup
