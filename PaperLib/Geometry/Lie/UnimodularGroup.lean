/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.BiInvariant
public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.Geometry.Lie.Adjoint.Derivation

import PaperLib.Topology.LocallyCompactGroupLie.Unimodularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic

/-!
# Modular Character, Determinant of Adjoint, and Cocompact Quotients of Lie Groups

This module connects the Haar modular character `Measure.modularCharacter` of a finite-dimensional
smooth real Lie group `G` to the determinant of the adjoint representation, and proves
unimodularity for Lie groups admitting a discrete cocompact subgroup (in particular a compact
quotient `Γ \ G`).

## Main declarations

* `LieGroup.modularCharacter_eq_abs_det_tangentAd`, `LieGroup.modularCharacter_eq_abs_det_Ad`:
  for every `g : G` in a finite-dimensional smooth real Lie group (without any countability or
  Lindelöf hypothesis), `(Measure.modularCharacter g : ℝ) = |det (tangentAd g)|` and
  `|det (Ad g)|`.
* `LieGroup.isUnimodular_groupLieAlgebra_of_isUnimodularGroup`,
  `LieGroup.isUnimodular_leftInvariantDerivation_of_isUnimodularGroup`: if `G` is unimodular as a
  locally compact group, then its Lie algebras `GroupLieAlgebra I G` and
  `LeftInvariantDerivation I G` are algebraically unimodular (`tr(ad_X) = 0`).
* `LieGroup.quotientHomeomorphOrbitRelQuotient`: canonical homeomorphism
  `(G ⧸ Γ) ≃ₜ MulAction.orbitRel.Quotient Γ G` via inversion `g ↦ g⁻¹`.
* `LieGroup.isUnimodularGroup_of_discreteTopology_of_isCocompact`,
  `LieGroup.isUnimodularGroup_of_discreteTopology_of_compactSpace_quotient`,
  `LieGroup.isUnimodular_groupLieAlgebra_of_discrete_cocompact`,
  `LieGroup.isUnimodular_groupLieAlgebra_of_discrete_compactSpace_quotient`,
  `LieGroup.isUnimodular_leftInvariantDerivation_of_discrete_cocompact`,
  `LieGroup.isUnimodular_leftInvariantDerivation_of_discrete_compactSpace_quotient`:
  a locally compact group (or smooth finite-dimensional real Lie group) admitting a discrete
  cocompact subgroup or compact quotient is unimodular, and its Lie algebra is unimodular.
* `LieGroup.isUnimodular_groupLieAlgebra_circle`,
  `LieGroup.isUnimodular_leftInvariantDerivation_circle`, `LieGroup.RealAffineGroup`:
  nontrivial positive (`Circle`) and negative (two-dimensional real affine Lie group `Aff⁺(ℝ)`)
  witnesses separating unimodular and non-unimodular Lie groups.

## References

* Shanlin Guan, Yuqin Guo, *Constant Chern holomorphic sectional curvature on two-step
  solvmanifolds*, arXiv:2610.34820 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Pointwise Topology

namespace LieGroup

/-! ### 1. Open-closed sigma-compact subgroup reduction -/

section OpenSubgroupReduction

variable {G : Type*} [Group G]

private noncomputable def compactGenPow (S : Set G) : ℕ → Set G
  | 0 => {1}
  | n + 1 => compactGenPow S n * S

private lemma isCompact_compactGenPow [TopologicalSpace G] [ContinuousMul G]
    {S : Set G} (hS : IsCompact S) :
    ∀ n : ℕ, IsCompact (compactGenPow S n)
  | 0 => isCompact_singleton
  | n + 1 => (isCompact_compactGenPow hS n).mul hS

private lemma compactGenPow_mul_subset {S : Set G} :
    ∀ m n : ℕ, compactGenPow S m * compactGenPow S n ⊆ compactGenPow S (m + n)
  | m, 0 => by
    intro x hx
    rcases Set.mem_mul.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff.mp hb, mul_one, add_zero]
    exact ha
  | m, n + 1 => by
    intro x hx
    rcases Set.mem_mul.mp hx with ⟨a, ha, y, hy, rfl⟩
    rcases Set.mem_mul.mp hy with ⟨b, hb, s, hs, rfl⟩
    rw [← mul_assoc, ← Nat.add_assoc]
    exact ⟨a * b, compactGenPow_mul_subset m n ⟨a, ha, b, hb, rfl⟩, s, hs, rfl⟩

private lemma mul_compactGenPow_comm {S : Set G} :
    ∀ n : ℕ, S * compactGenPow S n = compactGenPow S n * S
  | 0 => by ext x; simp [compactGenPow]
  | n + 1 => by
    change S * (compactGenPow S n * S) = (compactGenPow S n * S) * S
    rw [← mul_assoc, mul_compactGenPow_comm n]

private lemma inv_mem_compactGenPow {S : Set G} (hinv : ∀ x ∈ S, x⁻¹ ∈ S) :
    ∀ n : ℕ, ∀ x ∈ compactGenPow S n, x⁻¹ ∈ compactGenPow S n
  | 0, x, hx => by
    rw [Set.mem_singleton_iff.mp hx, inv_one]
    exact Set.mem_singleton 1
  | n + 1, x, hx => by
    rcases Set.mem_mul.mp hx with ⟨a, ha, s, hs, rfl⟩
    change (a * s)⁻¹ ∈ compactGenPow S n * S
    rw [mul_inv_rev, ← mul_compactGenPow_comm n]
    exact ⟨s⁻¹, hinv s hs, a⁻¹, inv_mem_compactGenPow hinv n a ha, rfl⟩

private lemma subset_compactGenPow_one {S : Set G} : S ⊆ compactGenPow S 1 := by
  intro s hs
  exact ⟨1, rfl, s, hs, one_mul s⟩

private lemma exists_openClosed_sigmaCompact_subgroup [TopologicalSpace G] [LocallyCompactSpace G]
    [ContinuousMul G] [ContinuousInv G] (g₀ : G) :
    ∃ (H₀ : Subgroup G), IsOpen (H₀ : Set G) ∧ IsClosed (H₀ : Set G) ∧
      SigmaCompactSpace ↥H₀ ∧ g₀ ∈ H₀ := by
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let V₀ : Set G := interior K₀
  have hV₀_open : IsOpen V₀ := isOpen_interior
  have h1V₀ : (1 : G) ∈ V₀ := mem_interior_iff_mem_nhds.mpr hK₀_nhds
  let H₀ : Subgroup G := Subgroup.closure (V₀ ∪ {g₀})
  have hV₀_sub : V₀ ⊆ (H₀ : Set G) :=
    Set.Subset.trans Set.subset_union_left Subgroup.subset_closure
  have hH₀_open : IsOpen (H₀ : Set G) :=
    Subgroup.isOpen_of_mem_nhds H₀ (Filter.mem_of_superset (hV₀_open.mem_nhds h1V₀) hV₀_sub)
  have hH₀_cl : IsClosed (H₀ : Set G) := H₀.isClosed_of_isOpen hH₀_open
  have hg₀ : g₀ ∈ H₀ := Subgroup.subset_closure (Set.subset_union_right rfl)
  let K₁ : Set G := K₀ ∩ (H₀ : Set G)
  have hK₁_comp : IsCompact K₁ := hK₀_comp.inter_right hH₀_cl
  let S₁ : Set G := K₁ ∪ K₁⁻¹ ∪ {1, g₀, g₀⁻¹}
  have hS₁_comp : IsCompact S₁ :=
    ((hK₁_comp.union hK₁_comp.inv).union
      (isCompact_singleton.union (isCompact_singleton.union isCompact_singleton)))
  have hS₁_sub : S₁ ⊆ (H₀ : Set G) := by
    intro x hx
    rcases hx with (hx | hx) | (rfl | rfl | rfl)
    · exact hx.2
    · change x⁻¹ ∈ K₁ at hx
      exact by simpa using H₀.inv_mem hx.2
    · exact H₀.one_mem
    · exact hg₀
    · exact H₀.inv_mem hg₀
  have hS₁_inv : ∀ x ∈ S₁, x⁻¹ ∈ S₁ := by
    intro x hx
    rcases hx with (hx | hx) | (rfl | rfl | rfl)
    · exact Or.inl (Or.inr (by simpa using hx))
    · change x⁻¹ ∈ K₁ at hx
      exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
  have hH₀_eq : (H₀ : Set G) = ⋃ n : ℕ, compactGenPow S₁ n := by
    apply Set.Subset.antisymm
    · let H' : Subgroup G :=
        { carrier := ⋃ n : ℕ, compactGenPow S₁ n
          one_mem' := Set.mem_iUnion.mpr ⟨0, Set.mem_singleton 1⟩
          mul_mem' := by
            rintro a b ha hb
            obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
            obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
            exact Set.mem_iUnion.mpr
              ⟨m + n, compactGenPow_mul_subset m n ⟨a, hm, b, hn, rfl⟩⟩
          inv_mem' := by
            rintro a ha
            obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
            exact Set.mem_iUnion.mpr ⟨n, inv_mem_compactGenPow hS₁_inv n a hn⟩ }
      have hsub : V₀ ∪ {g₀} ⊆ (H' : Set G) := by
        intro x hx
        refine Set.mem_iUnion.mpr ⟨1, subset_compactGenPow_one ?_⟩
        rcases hx with hx | rfl
        · exact Or.inl (Or.inl ⟨interior_subset hx, hV₀_sub hx⟩)
        · exact Or.inr (Or.inr (Or.inl rfl))
      exact Subgroup.closure_le H' |>.mpr hsub
    · refine Set.iUnion_subset fun n ↦ ?_
      induction n with
      | zero => exact Set.singleton_subset_iff.mpr H₀.one_mem
      | succ n ih =>
        intro x hx
        rcases Set.mem_mul.mp hx with ⟨a, ha, s, hs, rfl⟩
        exact H₀.mul_mem (ih ha) (hS₁_sub hs)
  have hemb : Topology.IsClosedEmbedding (Subtype.val : H₀ → G) :=
    hH₀_cl.isClosedEmbedding_subtypeVal
  have hσ : SigmaCompactSpace ↥H₀ := by
    refine ⟨⟨fun n ↦ Subtype.val ⁻¹' compactGenPow S₁ n, ?_, ?_⟩⟩
    · intro n
      exact hemb.isCompact_preimage (isCompact_compactGenPow hS₁_comp n)
    · rw [← Set.preimage_iUnion, ← hH₀_eq, Subtype.coe_preimage_self]
  exact ⟨H₀, hH₀_open, hH₀_cl, hσ, hg₀⟩

private lemma secondCountable_of_finiteDimensional_model
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) :
    SecondCountableTopology H :=
  I.isClosedEmbedding.isEmbedding.secondCountableTopology

@[instance_reducible]
private noncomputable def openSubgroupChartedSpace {H : Type*} [TopologicalSpace H]
    [TopologicalSpace G] [ChartedSpace H G] (H₀ : Subgroup G) (hH₀ : IsOpen (H₀ : Set G)) :
    ChartedSpace H ↥H₀ :=
  TopologicalSpace.Opens.instChartedSpace ⟨(H₀ : Set G), hH₀⟩

private lemma openSubgroup_lieGroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    (H₀ : Subgroup G) (hH₀ : IsOpen (H₀ : Set G)) :
    let _ : ChartedSpace H ↥H₀ := openSubgroupChartedSpace H₀ hH₀
    LieGroup I ∞ ↥H₀ := by
  let U₀ : Opens G := ⟨(H₀ : Set G), hH₀⟩
  let _ : ChartedSpace H ↥H₀ := openSubgroupChartedSpace H₀ hH₀
  have _ : IsManifold I ∞ U₀ := inferInstance
  have _ : ContMDiffMul I ∞ ↥H₀ :=
    { contMDiff_mul := by
        change ContMDiff (I.prod I) I ∞ (fun p : U₀ × U₀ ↦ (⟨(p.1 : G) * (p.2 : G),
          H₀.mul_mem p.1.property p.2.property⟩ : U₀))
        rw [← TauCeti.ContMDiff.subtypeVal_comp_iff U₀]
        have hcomp :
            (Subtype.val ∘ fun p : U₀ × U₀ ↦ (⟨(p.1 : G) *
                (p.2 : G), H₀.mul_mem p.1.property p.2.property⟩ :
              U₀)) =
              (fun p : G × G ↦ p.1 * p.2) ∘
                (fun p : U₀ × U₀ ↦ ((p.1 : G), (p.2 : G))) := by
          ext p; rfl
        rw [hcomp]
        exact (contMDiff_mul I ∞).comp
          ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk
            (contMDiff_subtypeVal.comp contMDiff_snd)) }
  exact
    { contMDiff_inv := by
        change ContMDiff I I ∞ (fun x : U₀ ↦ (⟨(x : G)⁻¹, H₀.inv_mem x.property⟩ : U₀))
        rw [← TauCeti.ContMDiff.subtypeVal_comp_iff U₀]
        have hcomp :
            (Subtype.val ∘ fun x : U₀ ↦ (⟨(x : G)⁻¹, H₀.inv_mem x.property⟩ : U₀)) =
              (fun x : G ↦ x⁻¹) ∘ (Subtype.val : U₀ → G) := by
          ext x; rfl
        rw [hcomp]
        exact (_root_.contMDiff_inv I ∞).comp contMDiff_subtypeVal }

private lemma modularCharacter_openSubgroup_eq [TopologicalSpace G] [LocallyCompactSpace G]
    [IsTopologicalGroup G] (H₀ : Subgroup G) (hH₀_open : IsOpen (H₀ : Set G))
    (g : H₀) :
    let _ : LocallyCompactSpace ↥(⟨H₀, hH₀_open⟩ : OpenSubgroup G) := inferInstance
    Measure.modularCharacter (G := ↥(⟨H₀, hH₀_open⟩ : OpenSubgroup G)) g =
      Measure.modularCharacter (g : G) := by
  exact _root_.OpenSubgroup.modularCharacter_eq ⟨H₀, hH₀_open⟩ g

end OpenSubgroupReduction

/-! ### 2. Modular character equals `|det (Ad_g)|` -/

section ModularCharacterDet

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private lemma modularCharacter_eq_abs_det_tangentAd_of_secondCountable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
    [LocallyCompactSpace K] [SecondCountableTopology K] [LieGroup I ∞ K]
    (g₀ : K) :
    (@Measure.modularCharacter K _ _ (topologicalGroup_of_lieGroup I ∞) _ g₀ : ℝ) =
      |LinearMap.det (TauCeti.Lie.tangentAd (I := I) g₀).toLinearMap| := by
  let _ : T2Space K := I.t2Space_of_lieGroup ∞
  have _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  let _ : LieGroup I 1 K :=
    LieGroup.of_le (I := I) (G := K) (m := 1) (n := ∞) (by simp)
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
  have _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
  let bE := Module.finBasis ℝ E
  let toE : GroupLieAlgebra I K →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let bLin : GroupLieAlgebra I K →ₗ[ℝ] GroupLieAlgebra I K →L[ℝ] ℝ :=
    { toFun := fun u ↦
        let f : GroupLieAlgebra I K →ₗ[ℝ] ℝ :=
          { toFun := fun v ↦ ∑ i, bE.repr (toE u) i * bE.repr (toE v) i
            map_add' := fun v₁ v₂ ↦ by
              simp only [map_add, FunLike.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c v ↦ by
              simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring }
        { toLinearMap := f
          cont := f.continuous_of_finiteDimensional }
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, map_add, add_mul,
          Finset.sum_add_distrib, add_apply]
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, map_smul,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          FunLike.coe_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  let b : GroupLieAlgebra I K →L[ℝ] GroupLieAlgebra I K →L[ℝ] ℝ :=
    { toLinearMap := bLin
      cont := bLin.continuous_of_finiteDimensional }
  have hb_symm : ∀ u v, b u v = b v u := fun u v ↦ by
    change ∑ i, bE.repr (toE u) i * bE.repr (toE v) i =
      ∑ i, bE.repr (toE v) i * bE.repr (toE u) i
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hb_pos : ∀ u, u ≠ 0 → 0 < b u u := fun u hu ↦ by
    change 0 < ∑ i, bE.repr (toE u) i * bE.repr (toE u) i
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ bE.repr (toE u) i * bE.repr (toE u) i :=
      fun i _ ↦ mul_self_nonneg _
    have hex : ∃ i ∈ Finset.univ, 0 < bE.repr (toE u) i * bE.repr (toE u) i := by
      by_contra hno
      push Not at hno
      apply hu
      have h0 : bE.repr (toE u) = 0 := by
        ext i
        have hle : bE.repr (toE u) i * bE.repr (toE u) i ≤ 0 := hno i (Finset.mem_univ i)
        have heq0 : bE.repr (toE u) i * bE.repr (toE u) i = 0 :=
          le_antisymm hle (mul_self_nonneg _)
        exact mul_self_eq_zero.mp heq0
      exact bE.repr.injective (h0.trans (map_zero bE.repr).symm)
    exact Finset.sum_pos' hnn hex
  let A : GroupLieAlgebra I K ≃ₗ[ℝ] GroupLieAlgebra I K :=
    (TauCeti.Lie.tangentAd (I := I) g₀).toLinearEquiv
  let b' : GroupLieAlgebra I K →L[ℝ] GroupLieAlgebra I K →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ (TauCeti.Lie.adjointContinuousLinearMap (I := I) g₀)).comp
      (b.comp (TauCeti.Lie.adjointContinuousLinearMap (I := I) g₀))
  have hb'_apply : ∀ u v, b' u v = b (A u) (A v) := fun u v ↦ by
    change b (TauCeti.Lie.adjointContinuousLinearMap (I := I) g₀ u)
        (TauCeti.Lie.adjointContinuousLinearMap (I := I) g₀ v) =
      b ((TauCeti.Lie.tangentAd (I := I) g₀) u) ((TauCeti.Lie.tangentAd (I := I) g₀) v)
    rw [TauCeti.Lie.tangentAd_apply, TauCeti.Lie.tangentAd_apply]
  have hb'_symm : ∀ u v, b' u v = b' v u := fun u v ↦ by
    rw [hb'_apply, hb'_apply, hb_symm]
  have hb'_pos : ∀ u, u ≠ 0 → 0 < b' u u := fun u hu ↦ by
    rw [hb'_apply]
    exact hb_pos (A u) (fun h ↦ hu (A.injective (h.trans A.map_zero.symm)))
  let gM :=
    TauCeti.leftInvariantMetric (I := I) (G := K) (m := 1) (n := ∞) (by simp) b hb_symm hb_pos
  let gM' :=
    TauCeti.leftInvariantMetric (I := I) (G := K) (m := 1) (n := ∞) (by simp) b' hb'_symm hb'_pos
  let K₁ := TauCeti.WithMetric gM
  let K₂ := TauCeti.WithMetric gM'
  have _ : T2Space K₁ := (TauCeti.WithMetric.homeomorph gM).isEmbedding.t2Space
  have _ : T2Space K₂ := (TauCeti.WithMetric.homeomorph gM').isEmbedding.t2Space
  let ν₁ : Measure K₁ := TauCeti.riemannianVolume I K₁
  let ν₂ : Measure K₂ := TauCeti.riemannianVolume I K₂
  let μ₁ : Measure K := ν₁.map TauCeti.WithMetric.ofWithMetric
  let μ₂ : Measure K := ν₂.map TauCeti.WithMetric.ofWithMetric
  have hhaar_of : ∀ (gX : Bundle.ContMDiffRiemannianMetric I 1 E (fun x : K ↦ TangentSpace I x))
      (_ : ∀ (x : K) (u v : GroupLieAlgebra I K),
        gX.inner x (mulInvariantVectorField u x) (mulInvariantVectorField v x) =
          gX.inner 1 u v),
      ((TauCeti.riemannianVolume I (TauCeti.WithMetric gX)).map
        TauCeti.WithMetric.ofWithMetric).IsHaarMeasure := by
    intro gX hL
    let KX := TauCeti.WithMetric gX
    let hX := TauCeti.WithMetric.homeomorph gX
    let νX : Measure KX := TauCeti.riemannianVolume I KX
    let μX : Measure K := νX.map TauCeti.WithMetric.ofWithMetric
    have _ : T2Space KX := hX.isEmbedding.t2Space
    have hmul_left : μX.IsMulLeftInvariant := by
      constructor
      intro k
      let Lk : KX ≃ₜ KX :=
        { toFun := fun x ↦ TauCeti.WithMetric.toWithMetric gX (k * x.ofWithMetric)
          invFun := fun x ↦ TauCeti.WithMetric.toWithMetric gX (k⁻¹ * x.ofWithMetric)
          left_inv := fun x ↦ by
            ext
            simp
          right_inv := fun x ↦ by
            ext
            simp
          continuous_toFun := TauCeti.WithMetric.continuous_toWithMetric.comp
            ((continuous_const_mul k).comp TauCeti.WithMetric.continuous_ofWithMetric)
          continuous_invFun := TauCeti.WithMetric.continuous_toWithMetric.comp
            ((continuous_const_mul k⁻¹).comp TauCeti.WithMetric.continuous_ofWithMetric) }
      have hLk_inner : ∀ (x : KX) (v w : TangentSpace I x),
          ⟪mfderiv I I Lk x v, mfderiv I I Lk x w⟫_ℝ = ⟪v, w⟫_ℝ := by
        intro x v w
        have hcomp : mfderiv I I Lk x =
            (mfderiv I I (TauCeti.WithMetric.toWithMetric gX) (k * x.ofWithMetric)).comp
              ((mfderiv I I (k * ·) x.ofWithMetric).comp
                (mfderiv I I TauCeti.WithMetric.ofWithMetric x)) := by
          have h1 : MDifferentiableAt I I (k * ·) x.ofWithMetric :=
            (contMDiffAt_mul_left (I := I) (n := 1)).mdifferentiableAt (by simp)
          have h2 : MDifferentiableAt I I (TauCeti.WithMetric.ofWithMetric : KX → K) x :=
            (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt
          have h3 : MDifferentiableAt I I (TauCeti.WithMetric.toWithMetric gX)
              (k * x.ofWithMetric) :=
            (TauCeti.WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
          exact (mfderiv_comp x h3 (h1.comp x h2)).trans
            (by rw [mfderiv_comp x h1 h2]; rfl)
        rw [TauCeti.WithMetric.inner_def (Lk x), TauCeti.WithMetric.inner_def x]
        change gX.inner (k * x.ofWithMetric) _ _ = gX.inner x.ofWithMetric _ _
        rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          TauCeti.WithMetric.mfderiv_ofWithMetric_apply (Lk x),
          TauCeti.WithMetric.mfderiv_toWithMetric_apply (k * x.ofWithMetric),
          TauCeti.WithMetric.mfderiv_ofWithMetric_apply (Lk x),
          TauCeti.WithMetric.mfderiv_toWithMetric_apply (k * x.ofWithMetric)]
        obtain ⟨a, ha⟩ := TauCeti.exists_mulInvariantVectorField_eq
          (mfderiv I I TauCeti.WithMetric.ofWithMetric x v)
        obtain ⟨c, hc⟩ := TauCeti.exists_mulInvariantVectorField_eq
          (mfderiv I I TauCeti.WithMetric.ofWithMetric x w)
        rw [← ha, ← hc, mfderiv_mul_left_mulInvariantVectorField,
          mfderiv_mul_left_mulInvariantVectorField, hL, hL]
      have hmp := Lk.measurePreserving_riemannianVolume hLk_inner
      change (νX.map TauCeti.WithMetric.ofWithMetric).map (k * ·) =
        νX.map TauCeti.WithMetric.ofWithMetric
      rw [Measure.map_map (continuous_const_mul k).measurable
        TauCeti.WithMetric.continuous_ofWithMetric.measurable]
      have hfun : (k * ·) ∘ TauCeti.WithMetric.ofWithMetric =
          TauCeti.WithMetric.ofWithMetric ∘ Lk := rfl
      rw [hfun, ← Measure.map_map TauCeti.WithMetric.continuous_ofWithMetric.measurable
        Lk.continuous.measurable, hmp.map_eq]
    have hfin : IsFiniteMeasureOnCompacts μX := by
      constructor
      intro C hC
      rw [show μX = νX.map TauCeti.WithMetric.ofWithMetric from rfl,
        Measure.map_apply TauCeti.WithMetric.continuous_ofWithMetric.measurable hC.measurableSet]
      have hpre : TauCeti.WithMetric.ofWithMetric ⁻¹' C =
          TauCeti.WithMetric.toWithMetric gX '' C := by
        ext z
        refine ⟨fun hz ↦ ⟨z.ofWithMetric, hz, rfl⟩, ?_⟩
        rintro ⟨x, hx, rfl⟩
        exact hx
      rw [hpre]
      exact (hC.image TauCeti.WithMetric.continuous_toWithMetric).measure_lt_top
    have hpos : μX.IsOpenPosMeasure := by
      constructor
      intro U hU hne
      rw [show μX = νX.map TauCeti.WithMetric.ofWithMetric from rfl,
        Measure.map_apply TauCeti.WithMetric.continuous_ofWithMetric.measurable hU.measurableSet]
      obtain ⟨x, hx⟩ := hne
      exact (hU.preimage TauCeti.WithMetric.continuous_ofWithMetric).measure_pos νX
        ⟨TauCeti.WithMetric.toWithMetric gX x, hx⟩ |>.ne'
    exact ⟨⟩
  have : μ₁.IsHaarMeasure := hhaar_of gM fun x u v ↦ by
    rw [TauCeti.leftInvariantMetric_inner_mulInvariantVectorField,
      TauCeti.leftInvariantMetric_inner_one]
  have : μ₂.IsHaarMeasure := hhaar_of gM' fun x u v ↦ by
    rw [TauCeti.leftInvariantMetric_inner_mulInvariantVectorField,
      TauCeti.leftInvariantMetric_inner_one]
  -- Right translation by `g₀` is an isometry from `K₁` to `K₂`, hence maps `μ₁` to `μ₂`.
  let Φ : K₁ ≃ₜ K₂ :=
    { toFun := fun x ↦ TauCeti.WithMetric.toWithMetric gM' (x.ofWithMetric * g₀)
      invFun := fun x ↦ TauCeti.WithMetric.toWithMetric gM (x.ofWithMetric * g₀⁻¹)
      left_inv := fun x ↦ by
        ext
        simp
      right_inv := fun x ↦ by
        ext
        simp
      continuous_toFun := TauCeti.WithMetric.continuous_toWithMetric.comp
        ((continuous_mul_const g₀).comp TauCeti.WithMetric.continuous_ofWithMetric)
      continuous_invFun := TauCeti.WithMetric.continuous_toWithMetric.comp
        ((continuous_mul_const g₀⁻¹).comp TauCeti.WithMetric.continuous_ofWithMetric) }
  have hΦ_inner : ∀ (x : K₁) (v w : TangentSpace I x),
      ⟪mfderiv I I Φ x v, mfderiv I I Φ x w⟫_ℝ = ⟪v, w⟫_ℝ := by
    intro x v w
    have hcomp : mfderiv I I Φ x =
        (mfderiv I I (TauCeti.WithMetric.toWithMetric gM') (x.ofWithMetric * g₀)).comp
          ((mfderiv I I (· * g₀) x.ofWithMetric).comp
            (mfderiv I I TauCeti.WithMetric.ofWithMetric x)) := by
      have h1 : MDifferentiableAt I I (· * g₀) x.ofWithMetric :=
        (contMDiffAt_mul_right (I := I) (n := 1)).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt I I (TauCeti.WithMetric.ofWithMetric : K₁ → K) x :=
        (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt
      have h3 : MDifferentiableAt I I (TauCeti.WithMetric.toWithMetric gM')
          (x.ofWithMetric * g₀) :=
        (TauCeti.WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
      exact (mfderiv_comp x h3 (h1.comp x h2)).trans
        (by rw [mfderiv_comp x h1 h2]; rfl)
    rw [TauCeti.WithMetric.inner_def (Φ x), TauCeti.WithMetric.inner_def x]
    change gM'.inner (x.ofWithMetric * g₀) _ _ = gM.inner x.ofWithMetric _ _
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply (Φ x),
      TauCeti.WithMetric.mfderiv_toWithMetric_apply (x.ofWithMetric * g₀),
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply (Φ x),
      TauCeti.WithMetric.mfderiv_toWithMetric_apply (x.ofWithMetric * g₀)]
    obtain ⟨a, ha⟩ := TauCeti.exists_mulInvariantVectorField_eq
      (mfderiv I I TauCeti.WithMetric.ofWithMetric x v)
    obtain ⟨c, hc⟩ := TauCeti.exists_mulInvariantVectorField_eq
      (mfderiv I I TauCeti.WithMetric.ofWithMetric x w)
    rw [← ha, ← hc, TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField,
      TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField,
      TauCeti.leftInvariantMetric_inner_mulInvariantVectorField,
      TauCeti.leftInvariantMetric_inner_mulInvariantVectorField, hb'_apply,
      ← TauCeti.Lie.tangentAd_apply, ← TauCeti.Lie.tangentAd_apply]
    dsimp only [A]
    simp only [LieEquiv.coe_toLinearEquiv, TauCeti.Lie.tangentAd_apply,
      TauCeti.Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv]
  have hmp_Φ : MeasurePreserving Φ ν₁ ν₂ := Φ.measurePreserving_riemannianVolume hΦ_inner
  have hμ₁_map : μ₁.map (· * g₀) = μ₂ := by
    change (ν₁.map TauCeti.WithMetric.ofWithMetric).map (· * g₀) =
      ν₂.map TauCeti.WithMetric.ofWithMetric
    rw [Measure.map_map (continuous_mul_const g₀).measurable
      TauCeti.WithMetric.continuous_ofWithMetric.measurable]
    have hfun : (· * g₀) ∘ TauCeti.WithMetric.ofWithMetric =
        TauCeti.WithMetric.ofWithMetric ∘ Φ := rfl
    rw [hfun, ← Measure.map_map TauCeti.WithMetric.continuous_ofWithMetric.measurable
      Φ.continuous.measurable, hmp_Φ.map_eq]
  -- Compare `μ₂` and `μ₁` via the chart volume densities at `1 : K`.
  let α₁ : K₁ := TauCeti.WithMetric.toWithMetric gM 1
  let α₂ : K₂ := TauCeti.WithMetric.toWithMetric gM' 1
  have hdens : ∀ x ∈ (chartAt H (1 : K)).source,
      TauCeti.chartVolumeDensity (I := I) α₂ (TauCeti.WithMetric.toWithMetric gM' x) =
        |LinearMap.det A.toLinearMap| *
          TauCeti.chartVolumeDensity (I := I) α₁ (TauCeti.WithMetric.toWithMetric gM x) := by
    intro x _
    let x₁ : K₁ := TauCeti.WithMetric.toWithMetric gM x
    let x₂ : K₂ := TauCeti.WithMetric.toWithMetric gM' x
    let v : Fin (Module.finrank ℝ E) → TangentSpace I x :=
      fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) (1 : K) i x
    let w : Fin (Module.finrank ℝ E) → GroupLieAlgebra I K :=
      fun i ↦ mfderiv I I (x⁻¹ * ·) x (v i)
    let W : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      Matrix.of fun i j ↦ bE.repr (toE (w j)) i
    let AL : E →ₗ[ℝ] E :=
      { toFun := fun u ↦ A u
        map_add' := fun u₁ u₂ ↦ map_add _ u₁ u₂
        map_smul' := fun c u ↦ map_smul _ c u }
    let MA : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      LinearMap.toMatrix bE bE AL
    have hG₁ : Riemannian.Tensor.chartGramMatrix (I := I) α₁ x₁ = Wᵀ * W := by
      ext i j
      simp only [Riemannian.Tensor.chartGramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
        W, Matrix.of_apply]
      rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame,
        TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame]
      change gM.inner x (v i) (v j) = ∑ k, bE.repr (toE (w i)) k * bE.repr (toE (w j)) k
      rw [TauCeti.leftInvariantMetric_inner]
      rfl
    have hG₂ : Riemannian.Tensor.chartGramMatrix (I := I) α₂ x₂ = (MA * W)ᵀ * (MA * W) := by
      ext i j
      simp only [Riemannian.Tensor.chartGramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame,
        TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame]
      change gM'.inner x (v i) (v j) =
        ∑ k, (∑ l, MA k l * W l i) * (∑ l, MA k l * W l j)
      rw [TauCeti.leftInvariantMetric_inner]
      change b' (w i) (w j) = _
      rw [hb'_apply]
      have hrep : ∀ m, ∀ k, bE.repr (toE (A (w m))) k = ∑ l, MA k l * W l m := fun m k ↦ by
        change bE.repr (AL (toE (w m))) k = _
        rw [← LinearMap.toMatrix_mulVec_repr bE bE AL (toE (w m))]
        rfl
      change ∑ k, bE.repr (toE (A (w i))) k * bE.repr (toE (A (w j))) k = _
      simp_rw [hrep]
    rw [TauCeti.chartVolumeDensity_def, TauCeti.chartVolumeDensity_def, hG₂, hG₁,
      Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose]
    dsimp only [MA]
    rw [LinearMap.det_toMatrix bE AL]
    have hsq : (LinearMap.det AL * W.det) * (LinearMap.det AL * W.det) =
        LinearMap.det AL ^ 2 * (W.det * W.det) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rfl
  obtain ⟨C, hC_comp, hC_nhds, hC_sub⟩ :=
    exists_compact_subset (chartAt H (1 : K)).open_source (mem_chart_source H (1 : K))
  let s : Set K := interior C
  have hs_open : IsOpen s := isOpen_interior
  have hs_ne : s.Nonempty := ⟨1, hC_nhds⟩
  have hs_sub : s ⊆ (chartAt H (1 : K)).source := interior_subset.trans hC_sub
  have hs_pos : 0 < μ₁ s := hs_open.measure_pos μ₁ hs_ne
  have hs_lt : μ₁ s < ⊤ := (measure_mono interior_subset).trans_lt hC_comp.measure_lt_top
  have hμ₁_s : μ₁ s =
      ∫⁻ y in extChartAt I (1 : K) '' s,
        ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α₁
          (TauCeti.WithMetric.toWithMetric gM ((extChartAt I (1 : K)).symm y)))
          ∂(Module.finBasis ℝ E).addHaar := by
    rw [show μ₁ = ν₁.map TauCeti.WithMetric.ofWithMetric from rfl,
      Measure.map_apply TauCeti.WithMetric.continuous_ofWithMetric.measurable hs_open.measurableSet]
    have hpre : TauCeti.WithMetric.ofWithMetric ⁻¹' s =
        TauCeti.WithMetric.toWithMetric gM '' s := by
      ext z
      refine ⟨fun hz ↦ ⟨z.ofWithMetric, hz, rfl⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      exact hx
    have hsub1 : TauCeti.WithMetric.toWithMetric gM '' s ⊆ (chartAt H α₁).source := by
      rintro _ ⟨x, hx, rfl⟩
      exact (TauCeti.WithMetric.mem_chartAt_source_iff α₁ _).mpr (hs_sub hx)
    have hs1_meas : MeasurableSet (TauCeti.WithMetric.toWithMetric gM '' s) :=
      hpre ▸ hs_open.measurableSet.preimage TauCeti.WithMetric.continuous_ofWithMetric.measurable
    rw [hpre, TauCeti.riemannianVolume_apply_of_subset hsub1,
      TauCeti.chartRiemannianVolume_apply α₁ hs1_meas]
    have himg : extChartAt I α₁ ''
        ((TauCeti.WithMetric.toWithMetric gM '' s) ∩ (extChartAt I α₁).source) =
        extChartAt I (1 : K) '' s := by
      rw [Set.inter_eq_left.mpr (by rwa [extChartAt_source])]
      ext y
      simp only [Set.mem_image]
      refine ⟨fun ⟨_, ⟨x, hx, hzx⟩, hy⟩ ↦ ⟨x, hx, ?_⟩,
        fun ⟨x, hx, hx'⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, ?_⟩⟩
      · rw [← hzx, TauCeti.WithMetric.extChartAt_apply,
          TauCeti.WithMetric.ofWithMetric_toWithMetric,
          TauCeti.WithMetric.ofWithMetric_toWithMetric] at hy
        exact hy
      · rw [TauCeti.WithMetric.extChartAt_apply,
          TauCeti.WithMetric.ofWithMetric_toWithMetric,
          TauCeti.WithMetric.ofWithMetric_toWithMetric]
        exact hx'
    rw [himg]
    congr 2
    ext y
    rw [TauCeti.WithMetric.extChartAt_symm_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have hμ₂_s : μ₂ s =
      ∫⁻ y in extChartAt I (1 : K) '' s,
        ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α₂
          (TauCeti.WithMetric.toWithMetric gM' ((extChartAt I (1 : K)).symm y)))
          ∂(Module.finBasis ℝ E).addHaar := by
    rw [show μ₂ = ν₂.map TauCeti.WithMetric.ofWithMetric from rfl,
      Measure.map_apply TauCeti.WithMetric.continuous_ofWithMetric.measurable hs_open.measurableSet]
    have hpre : TauCeti.WithMetric.ofWithMetric ⁻¹' s =
        TauCeti.WithMetric.toWithMetric gM' '' s := by
      ext z
      refine ⟨fun hz ↦ ⟨z.ofWithMetric, hz, rfl⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      exact hx
    have hsub2 : TauCeti.WithMetric.toWithMetric gM' '' s ⊆ (chartAt H α₂).source := by
      rintro _ ⟨x, hx, rfl⟩
      exact (TauCeti.WithMetric.mem_chartAt_source_iff α₂ _).mpr (hs_sub hx)
    have hs2_meas : MeasurableSet (TauCeti.WithMetric.toWithMetric gM' '' s) :=
      hpre ▸ hs_open.measurableSet.preimage TauCeti.WithMetric.continuous_ofWithMetric.measurable
    rw [hpre, TauCeti.riemannianVolume_apply_of_subset hsub2,
      TauCeti.chartRiemannianVolume_apply α₂ hs2_meas]
    have himg : extChartAt I α₂ ''
        ((TauCeti.WithMetric.toWithMetric gM' '' s) ∩ (extChartAt I α₂).source) =
        extChartAt I (1 : K) '' s := by
      rw [Set.inter_eq_left.mpr (by rwa [extChartAt_source])]
      ext y
      simp only [Set.mem_image]
      refine ⟨fun ⟨_, ⟨x, hx, hzx⟩, hy⟩ ↦ ⟨x, hx, ?_⟩,
        fun ⟨x, hx, hx'⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, ?_⟩⟩
      · rw [← hzx, TauCeti.WithMetric.extChartAt_apply,
          TauCeti.WithMetric.ofWithMetric_toWithMetric,
          TauCeti.WithMetric.ofWithMetric_toWithMetric] at hy
        exact hy
      · rw [TauCeti.WithMetric.extChartAt_apply,
          TauCeti.WithMetric.ofWithMetric_toWithMetric,
          TauCeti.WithMetric.ofWithMetric_toWithMetric]
        exact hx'
    rw [himg]
    congr 2
    ext y
    rw [TauCeti.WithMetric.extChartAt_symm_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have hμ₂_eq_s : μ₂ s = ENNReal.ofReal |LinearMap.det A.toLinearMap| * μ₁ s := by
    have himg_meas : MeasurableSet (extChartAt I (1 : K) '' s) := by
      have hs' : s ⊆ (extChartAt I (1 : K)).source := by rwa [extChartAt_source]
      exact hs_open.measurableSet.image_extChartAt (1 : K) hs'
    rw [hμ₂_s, hμ₁_s, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun himg_meas ?_
    rintro y ⟨x, hx, rfl⟩
    have hleft : (extChartAt I (1 : K)).symm (extChartAt I (1 : K) x) = x :=
      (extChartAt I (1 : K)).left_inv ((extChartAt_source (I := I) (1 : K)).symm ▸ hs_sub hx)
    dsimp only
    rw [hleft, hdens x (hs_sub hx), ENNReal.ofReal_mul (abs_nonneg _)]
  have hhaar_eq : μ₂ = Measure.haarScalarFactor μ₂ μ₁ • μ₁ :=
    Measure.isMulLeftInvariant_eq_smul μ₂ μ₁
  have hfactor : (Measure.haarScalarFactor μ₂ μ₁ : ℝ≥0∞) =
      ENNReal.ofReal |LinearMap.det A.toLinearMap| := by
    have hs_eq : (Measure.haarScalarFactor μ₂ μ₁ : ℝ≥0∞) * μ₁ s =
        ENNReal.ofReal |LinearMap.det A.toLinearMap| * μ₁ s := by
      have h := congrArg (fun ν : Measure K ↦ ν s) hhaar_eq
      change μ₂ s = (Measure.haarScalarFactor μ₂ μ₁ : ℝ≥0∞) * μ₁ s at h
      exact h.symm.trans hμ₂_eq_s
    exact (ENNReal.mul_left_inj hs_pos.ne' hs_lt.ne).mp hs_eq
  have hμ₁_right : μ₁.map (· * g₀) = ENNReal.ofReal |LinearMap.det A.toLinearMap| • μ₁ := by
    rw [hμ₁_map, hhaar_eq, ← hfactor]
    rfl
  obtain ⟨⟨f, hf_cont⟩, hf_comp, hf_nn, hf_one⟩ := exists_continuous_nonneg_pos (1 : K)
  have hf_int_pos : 0 < ∫ x : K, f x ∂μ₁ :=
    hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf_comp hf_nn hf_one
  have hint_eq : ∫ x : K, f (x * g₀) ∂μ₁ = |LinearMap.det A.toLinearMap| * ∫ x : K, f x ∂μ₁ := by
    have hmap := integral_map (continuous_mul_const g₀).measurable.aemeasurable
      hf_cont.aestronglyMeasurable (μ := μ₁) (φ := (· * g₀))
    change ∫ y : K, f y ∂(μ₁.map (· * g₀)) = ∫ x : K, f (x * g₀) ∂μ₁ at hmap
    rw [← hmap, hμ₁_right, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  have hmod := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μ₁) hf_cont hf_comp g₀
  rw [smul_eq_mul, hint_eq] at hmod
  exact (mul_right_cancel₀ hf_int_pos.ne' hmod).symm

/-- On any finite-dimensional smooth real Lie group `G`, the Haar modular character equals the
absolute determinant of the tangent adjoint automorphism `TauCeti.Lie.tangentAd`. -/
theorem modularCharacter_eq_abs_det_tangentAd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LocallyCompactSpace G] [LieGroup I ∞ G] (g : G) :
    (@Measure.modularCharacter G _ _ (topologicalGroup_of_lieGroup I ∞) _ g : ℝ) =
      |LinearMap.det (TauCeti.Lie.tangentAd (I := I) g).toLinearMap| := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨H₀, hH₀_open, hH₀_cl, hσ, hg⟩ :=
    exists_openClosed_sigmaCompact_subgroup g
  let U₀ : Opens G := ⟨(H₀ : Set G), hH₀_open⟩
  let _ : ChartedSpace H ↥H₀ := openSubgroupChartedSpace H₀ hH₀_open
  let _ : LieGroup I ∞ ↥H₀ := openSubgroup_lieGroup (I := I) H₀ hH₀_open
  have _ : LocallyCompactSpace ↥H₀ := hH₀_cl.locallyCompactSpace
  have _ : SecondCountableTopology H := secondCountable_of_finiteDimensional_model E H I
  have _ : SecondCountableTopology ↥H₀ := ChartedSpace.secondCountable_of_sigmaCompact H ↥H₀
  let g₀ : H₀ := ⟨g, hg⟩
  have hmod_sub := modularCharacter_openSubgroup_eq H₀ hH₀_open g₀
  have hdet_sub := modularCharacter_eq_abs_det_tangentAd_of_secondCountable (I := I) g₀
  rw [hmod_sub] at hdet_sub
  rw [hdet_sub]
  -- Transport `det (tangentAd g₀)` across `Subtype.val : H₀ → G`.
  let _ : LieGroup I 1 G := LieGroup.of_le (I := I) (G := G) (m := 1) (n := ∞) (by simp)
  let _ : LieGroup I 1 ↥H₀ := LieGroup.of_le (I := I) (G := ↥H₀) (m := 1) (n := ∞) (by simp)
  let Lclm := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (⟨1, H₀.one_mem⟩ : U₀)
  let L : GroupLieAlgebra I ↥H₀ ≃ₗ[ℝ] GroupLieAlgebra I G := Lclm.toLinearEquiv
  have hnat : ∀ ξ : GroupLieAlgebra I ↥H₀,
      L ((TauCeti.Lie.tangentAd (I := I) g₀).toLinearMap ξ) =
        (TauCeti.Lie.tangentAd (I := I) g).toLinearMap (L ξ) := fun ξ ↦ by
    have h := MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap
      (I := I) (J := I) H₀.subtype g₀ ξ
    have hL : (H₀.subtype.groupLieAlgebraMap I I : GroupLieAlgebra I ↥H₀ → GroupLieAlgebra I G) =
        L := by
      ext1 v
      rw [MonoidHom.groupLieAlgebraMap_apply]
      exact DFunLike.congr_fun
        (TauCeti.Manifold.mfderiv_subtype_val (I := I) (⟨1, H₀.one_mem⟩ : U₀)) v
    simpa only [LieEquiv.coe_toLieHom, LieHom.coe_toLinearMap, TauCeti.Lie.tangentAd_apply, hL,
      Subgroup.coe_subtype] using h
  have hconj : (TauCeti.Lie.tangentAd (I := I) g₀).toLinearMap =
      L.symm ∘ₗ (TauCeti.Lie.tangentAd (I := I) g).toLinearMap ∘ₗ L.toLinearMap := by
    ext ξ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← hnat ξ,
        LinearEquiv.symm_apply_apply]
  have hdet : LinearMap.det (TauCeti.Lie.tangentAd (I := I) g₀).toLinearMap =
      LinearMap.det (TauCeti.Lie.tangentAd (I := I) g).toLinearMap := by
    rw [hconj]
    simpa only [LinearEquiv.symm_symm] using
      LinearMap.det_conj (TauCeti.Lie.tangentAd (I := I) g).toLinearMap L.symm
  rw [hdet]

/-- On any finite-dimensional smooth real Lie group `G`, the Haar modular character equals the
absolute determinant of the derivation adjoint automorphism `TauCeti.Lie.Ad`. -/
theorem modularCharacter_eq_abs_det_Ad
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LocallyCompactSpace G] [LieGroup I ∞ G] (g : G) :
    (@Measure.modularCharacter G _ _ (topologicalGroup_of_lieGroup I ∞) _ g : ℝ) =
      |LinearMap.det (TauCeti.Lie.Ad (I := I) g).toLinearEquiv.toLinearMap| := by
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hconj : (TauCeti.Lie.Ad (I := I) g).toLinearEquiv.toLinearMap =
      e.toLinearEquiv.symm.toLinearMap ∘ₗ
        (TauCeti.Lie.tangentAd (I := I) g).toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap := by
    ext D
    simp only [LinearMap.comp_apply, LieEquiv.coe_toLinearEquiv, LinearEquiv.coe_toLinearMap,
      TauCeti.Lie.Ad_apply]
    rfl
  have hdet : LinearMap.det (TauCeti.Lie.Ad (I := I) g).toLinearEquiv.toLinearMap =
      LinearMap.det (TauCeti.Lie.tangentAd (I := I) g).toLinearMap := by
    rw [hconj]
    simpa only [LinearEquiv.symm_symm] using
      LinearMap.det_conj (TauCeti.Lie.tangentAd (I := I) g).toLinearMap e.toLinearEquiv.symm
  rw [hdet, modularCharacter_eq_abs_det_tangentAd (I := I)]

end ModularCharacterDet

/-! ### 3. Unimodularity of the Lie algebra from unimodularity of the Lie group -/

section UnimodularGroupToLieAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
open scoped Matrix.Norms.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LocallyCompactSpace G] [LieGroup I ∞ G]

/-- If a finite-dimensional smooth real Lie group `G` is unimodular (`IsUnimodularGroup G`), then
its tangent Lie algebra `GroupLieAlgebra I G` is algebraically unimodular (`tr(ad_X) = 0`). -/
theorem isUnimodular_groupLieAlgebra_of_isUnimodularGroup
    (huni : @MeasureTheory.IsUnimodularGroup G _ _ (topologicalGroup_of_lieGroup I ∞) _) :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I G) := by
  rw [LieAlgebra.isUnimodular_iff]
  intro X
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup I 1 G := LieGroup.of_le (I := I) (G := G) (m := 1) (n := ∞) (by simp)
  let adL : G → (E →ₗ[ℝ] E) := fun g ↦
    { toFun := fun v ↦ TauCeti.Lie.tangentAd (I := I) g v
      map_add' := fun u v ↦ map_add _ u v
      map_smul' := fun c v ↦ map_smul _ c v }
  let fX : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ LieAlgebra.ad ℝ (GroupLieAlgebra I G) X v
      map_add' := fun u v ↦ map_add _ u v
      map_smul' := fun c v ↦ map_smul _ c v }
  let b := Module.finBasis ℝ E
  let γ : ℝ → G := fun t ↦ _root_.mulInvariantExp (I := I) (G := G) (t • X)
  let M : ℝ → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := fun t ↦
    LinearMap.toMatrix b b (adL (γ t))
  let f : ℝ → ℝ := fun t ↦ (M t).det
  have hf_abs : ∀ t : ℝ, |f t| = 1 := fun t ↦ by
    have hmod := modularCharacter_eq_abs_det_tangentAd (I := I) (γ t)
    have h1 : (Measure.modularCharacter (γ t) : ℝ) = 1 := by
      rw [huni (γ t), NNReal.coe_one]
    have hdet_eq : LinearMap.det (TauCeti.Lie.tangentAd (I := I) (γ t)).toLinearMap =
        (M t).det :=
      (LinearMap.det_toMatrix b (adL (γ t))).symm
    rw [h1, hdet_eq] at hmod
    exact hmod.symm
  have hM0 : M 0 = 1 := by
    have hγ0 : γ 0 = 1 := by simp [γ]
    have had1 : adL 1 = LinearMap.id := by
      ext v
      change (TauCeti.Lie.tangentAd (I := I) (1 : G)) v = v
      rw [map_one]
      rfl
    simp only [M, hγ0, had1]
    exact LinearMap.toMatrix_id b
  have hf_zero : f 0 = 1 := by simp [f, hM0]
  have hf_cont : Continuous f := by
    have hγ_cont : Continuous γ := by
      have h := _root_.contMDiff_mulInvariantExp_smul (I := I) (G := G) X
      dsimp only at h
      exact h.continuous
    let adCLM : G → (E →L[ℝ] E) := fun g ↦ TauCeti.Lie.adjointContinuousLinearMap (I := I) g
    have hAd_cont : Continuous (fun t : ℝ ↦ adCLM (γ t)) :=
      (TauCeti.Lie.contMDiff_adjointContinuousLinearMap (I := I) (G := G)).continuous.comp hγ_cont
    have hdet_cont : Continuous fun t : ℝ ↦ LinearMap.det (adCLM (γ t) : E →ₗ[ℝ] E) :=
      (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := E) (r := 0)).continuous.comp hAd_cont
    have hfun_eq : f = fun t : ℝ ↦ LinearMap.det (adCLM (γ t) : E →ₗ[ℝ] E) := by
      ext t
      dsimp only [f, M]
      rw [LinearMap.det_toMatrix b]
      congr 1
      ext v
      exact TauCeti.Lie.tangentAd_apply (I := I) (γ t) v
    rw [hfun_eq]
    exact hdet_cont
  have hf_const : f = fun _ ↦ 1 := funext fun t ↦ by
    rcases (abs_eq (zero_le_one' ℝ)).mp (hf_abs t) with h1 | hm1
    · exact h1
    · exfalso
      have h0 : ∃ s ∈ Set.Icc (min 0 t) (max 0 t), f s = 0 := by
        rcases le_total 0 t with h | h
        · rw [min_eq_left h, max_eq_right h]
          apply intermediate_value_Icc' h hf_cont.continuousOn
          rw [hf_zero, hm1]
          exact ⟨by norm_num, by norm_num⟩
        · rw [min_eq_right h, max_eq_left h]
          apply intermediate_value_Icc h hf_cont.continuousOn
          rw [hm1, hf_zero]
          exact ⟨by norm_num, by norm_num⟩
      obtain ⟨s, _, hs⟩ := h0
      have h1 := hf_abs s
      rw [hs, abs_zero] at h1
      exact zero_ne_one h1
  let B : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b b fX
  have hM_entries : ∀ i j, HasDerivAt (fun t : ℝ ↦ M t i j) (B i j) 0 := fun i j ↦ by
    have hcol := TauCeti.Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero
      (I := I) (G := G) X (b j)
    let φ : E →L[ℝ] ℝ :=
      { toLinearMap := b.coord i
        cont := (b.coord i).continuous_of_finiteDimensional }
    have hφ := φ.hasFDerivAt.comp_hasDerivAt 0 hcol
    have hfunM : (fun t : ℝ ↦ M t i j) =
        fun t : ℝ ↦ b.repr (adL (γ t) (b j)) i :=
      funext fun t ↦ LinearMap.toMatrix_apply b b (adL (γ t)) i j
    rw [hfunM]
    dsimp only [B]
    rw [LinearMap.toMatrix_apply]
    exact hφ
  have hM_pi : HasDerivAt (fun t i j ↦ M t i j) (fun i j ↦ B i j) 0 :=
    hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ hM_entries i j
  let rowsToMatLin :
      (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) →ₗ[ℝ]
        Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap
  let rowsToMat :
      (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) →L[ℝ]
        Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    { toLinearMap := rowsToMatLin
      cont := rowsToMatLin.continuous_of_finiteDimensional }
  have hf_deriv : HasDerivAt f (Matrix.trace B) 0 := by
    have hM_deriv := rowsToMat.hasFDerivAt.comp_hasDerivAt 0 hM_pi
    have hdet := Matrix.hasFDerivAt_det_one.comp_hasDerivAt_of_eq 0 hM_deriv
      (by ext i j; simp [rowsToMat, rowsToMatLin, hM0])
    convert hdet
    · ext t; rfl
    · exact (Matrix.traceLinearMap_apply (Fin (Module.finrank ℝ E)) ℝ ℝ B).symm
  have hf_deriv0 : HasDerivAt f 0 0 := by
    rw [hf_const]
    exact hasDerivAt_const 0 1
  have htr : Matrix.trace B = 0 := hf_deriv.unique hf_deriv0
  change LinearMap.trace ℝ E fX = 0
  rw [LinearMap.trace_eq_matrix_trace ℝ b fX]
  exact htr

/-- If a finite-dimensional smooth real Lie group `G` is unimodular (`IsUnimodularGroup G`), then
its derivation Lie algebra `LeftInvariantDerivation I G` is unimodular. -/
theorem isUnimodular_leftInvariantDerivation_of_isUnimodularGroup
    (huni : @MeasureTheory.IsUnimodularGroup G _ _ (topologicalGroup_of_lieGroup I ∞) _) :
    LieAlgebra.IsUnimodular ℝ (LeftInvariantDerivation I G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  exact (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).isUnimodular_iff.mpr
    (isUnimodular_groupLieAlgebra_of_isUnimodularGroup (I := I) huni)

end UnimodularGroupToLieAlgebra

/-! ### 4. Cocompact discrete subgroups and compact quotients imply unimodularity -/

section CocompactQuotientUnimodularity

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The canonical homeomorphism `(G ⧸ Γ) ≃ₜ MulAction.orbitRel.Quotient Γ G` induced by
inversion `g ↦ g⁻¹` on a topological group `G`. -/
def quotientHomeomorphOrbitRelQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousInv G] (Γ : Subgroup G) :
    (G ⧸ Γ) ≃ₜ MulAction.orbitRel.Quotient Γ G where
  toFun := Quotient.lift (fun g : G ↦ Quotient.mk (MulAction.orbitRel Γ G) g⁻¹) fun a b hab ↦ by
    apply Quotient.sound
    change (QuotientGroup.leftRel Γ) a b at hab
    rw [QuotientGroup.leftRel_apply] at hab
    refine ⟨⟨a⁻¹ * b, hab⟩, ?_⟩
    change (a⁻¹ * b) * b⁻¹ = a⁻¹
    simp [mul_assoc]
  invFun := Quotient.lift (fun g : G ↦ Quotient.mk (QuotientGroup.leftRel Γ) g⁻¹) fun a b hab ↦ by
    apply Quotient.sound
    rcases hab with ⟨γ, hγ⟩
    change (QuotientGroup.leftRel Γ) a⁻¹ b⁻¹
    rw [QuotientGroup.leftRel_apply, inv_inv]
    have hγ' : (γ : G) * b = a := hγ
    rw [← hγ', mul_assoc, mul_inv_cancel, mul_one]
    exact γ.property
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h g =>
      change Quotient.mk (QuotientGroup.leftRel Γ) (g⁻¹⁻¹ : G) =
        Quotient.mk (QuotientGroup.leftRel Γ) g
      rw [inv_inv]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h g =>
      change Quotient.mk (MulAction.orbitRel Γ G) (g⁻¹⁻¹ : G) =
        Quotient.mk (MulAction.orbitRel Γ G) g
      rw [inv_inv]
  continuous_toFun := by
    change Continuous (Quotient.lift (fun g : G ↦ Quotient.mk (MulAction.orbitRel Γ G) g⁻¹) _)
    rw [QuotientGroup.isQuotientMap_mk Γ |>.continuous_iff]
    exact continuous_quot_mk.comp continuous_inv
  continuous_invFun := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact QuotientGroup.continuous_mk.comp continuous_inv

/-- Every locally compact Hausdorff topological group admitting a discrete cocompact subgroup is
unimodular (`IsUnimodularGroup G`). -/
theorem isUnimodularGroup_of_discreteTopology_of_isCocompact {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [Γ.IsCocompact] :
    MeasureTheory.IsUnimodularGroup G := by
  have hcl : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have huni : @MeasureTheory.IsUnimodularGroup ↥Γ _ _ _ hcl.locallyCompactSpace := by
    convert MeasureTheory.isUnimodularGroup_of_discreteTopology ↥Γ
  exact MeasureTheory.isUnimodularGroup_of_isCocompact_isUnimodularGroup Γ hcl huni

/-- Every locally compact Hausdorff topological group admitting a discrete subgroup `Γ` with
compact left-action quotient `MulAction.orbitRel.Quotient Γ G` (`Γ \ G`) is unimodular. -/
theorem isUnimodularGroup_of_discreteTopology_of_compactSpace_quotient {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (MulAction.orbitRel.Quotient Γ G)] :
    MeasureTheory.IsUnimodularGroup G := by
  have : CompactSpace (G ⧸ Γ) := (quotientHomeomorphOrbitRelQuotient Γ).symm.compactSpace
  have : Γ.IsCocompact := ⟨this⟩
  exact isUnimodularGroup_of_discreteTopology_of_isCocompact Γ

section LieGroupCocompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LocallyCompactSpace G] [LieGroup I ∞ G]

/-- A finite-dimensional smooth real Lie group admitting a discrete cocompact subgroup has an
algebraically unimodular tangent Lie algebra `GroupLieAlgebra I G`. -/
theorem isUnimodular_groupLieAlgebra_of_discrete_cocompact
    (Γ : Subgroup G) [DiscreteTopology Γ] [Γ.IsCocompact] :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact isUnimodular_groupLieAlgebra_of_isUnimodularGroup (I := I)
    (isUnimodularGroup_of_discreteTopology_of_isCocompact Γ)

/-- A finite-dimensional smooth real Lie group admitting a discrete subgroup with compact quotient
`MulAction.orbitRel.Quotient Γ G` has an algebraically unimodular tangent Lie algebra. -/
theorem isUnimodular_groupLieAlgebra_of_discrete_compactSpace_quotient
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (MulAction.orbitRel.Quotient Γ G)] :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : CompactSpace (G ⧸ Γ) := (quotientHomeomorphOrbitRelQuotient Γ).symm.compactSpace
  have : Γ.IsCocompact := ⟨this⟩
  exact isUnimodular_groupLieAlgebra_of_discrete_cocompact (I := I) Γ

/-- A finite-dimensional smooth real Lie group admitting a discrete cocompact subgroup has a
unimodular derivation Lie algebra `LeftInvariantDerivation I G`. -/
theorem isUnimodular_leftInvariantDerivation_of_discrete_cocompact
    (Γ : Subgroup G) [DiscreteTopology Γ] [Γ.IsCocompact] :
    LieAlgebra.IsUnimodular ℝ (LeftInvariantDerivation I G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact isUnimodular_leftInvariantDerivation_of_isUnimodularGroup (I := I)
    (isUnimodularGroup_of_discreteTopology_of_isCocompact Γ)

/-- A finite-dimensional smooth real Lie group admitting a discrete subgroup with compact quotient
`MulAction.orbitRel.Quotient Γ G` has a unimodular derivation Lie algebra. -/
theorem isUnimodular_leftInvariantDerivation_of_discrete_compactSpace_quotient
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (MulAction.orbitRel.Quotient Γ G)] :
    LieAlgebra.IsUnimodular ℝ (LeftInvariantDerivation I G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : CompactSpace (G ⧸ Γ) := (quotientHomeomorphOrbitRelQuotient Γ).symm.compactSpace
  have : Γ.IsCocompact := ⟨this⟩
  exact isUnimodular_leftInvariantDerivation_of_discrete_cocompact (I := I) Γ

end LieGroupCocompact

end CocompactQuotientUnimodularity

/-! ### 5. Positive (`Circle`) and negative (`RealAffineGroup`) Lie group witnesses -/

section Witnesses

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Positive compact Lie group witness: `GroupLieAlgebra (𝓡 1) Circle` is unimodular. -/
theorem isUnimodular_groupLieAlgebra_circle :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  let _ : LieGroup (𝓡 1) ∞ Circle :=
    LieGroup.of_le (I := 𝓡 1) (G := Circle) (m := ∞) (n := ω) (by simp)
  isUnimodular_groupLieAlgebra_of_isUnimodularGroup (I := 𝓡 1)
    MeasureTheory.isUnimodularGroup_circle

/-- Positive compact Lie group witness: `LeftInvariantDerivation (𝓡 1) Circle` is unimodular. -/
theorem isUnimodular_leftInvariantDerivation_circle :
    LieAlgebra.IsUnimodular ℝ (LeftInvariantDerivation (𝓡 1) Circle) :=
  let _ : LieGroup (𝓡 1) ∞ Circle :=
    LieGroup.of_le (I := 𝓡 1) (G := Circle) (m := ∞) (n := ω) (by simp)
  isUnimodular_leftInvariantDerivation_of_isUnimodularGroup (I := 𝓡 1)
    MeasureTheory.isUnimodularGroup_circle

/-- The connected two-dimensional real affine Lie group `Aff⁺(ℝ) = ℝ_{>0} ⋉ ℝ` with
multiplication `(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, b₁ + a₁ * b₂)`. -/
@[ext]
structure RealAffineGroup where
  /-- Coordinate pair `(a, b) ∈ ℝ × ℝ` representing `x ↦ a * x + b`. -/
  toPair : ℝ × ℝ
  /-- Strict positivity `0 < a` of the scaling coordinate. -/
  fst_pos : 0 < toPair.1

namespace RealAffineGroup

/-- Scaling coordinate of an element of `RealAffineGroup`. -/
def scale (g : RealAffineGroup) : ℝ := g.toPair.1

/-- Translation coordinate of an element of `RealAffineGroup`. -/
def shift (g : RealAffineGroup) : ℝ := g.toPair.2

/-- The scaling coordinate of `g : RealAffineGroup` is strictly positive. -/
theorem scale_pos (g : RealAffineGroup) : 0 < g.scale := g.fst_pos

/-- The scaling coordinate of `g : RealAffineGroup` is nonzero. -/
theorem scale_ne_zero (g : RealAffineGroup) : g.scale ≠ 0 := g.scale_pos.ne'

noncomputable instance : Group RealAffineGroup where
  mul g h := ⟨(g.toPair.1 * h.toPair.1, g.toPair.2 + g.toPair.1 * h.toPair.2),
    mul_pos g.fst_pos h.fst_pos⟩
  one := ⟨(1, 0), one_pos⟩
  inv g := ⟨(g.toPair.1⁻¹, -g.toPair.1⁻¹ * g.toPair.2), inv_pos.mpr g.fst_pos⟩
  mul_assoc a b c := by
    apply RealAffineGroup.ext
    ext
    · exact mul_assoc _ _ _
    · change (a.toPair.2 + a.toPair.1 * b.toPair.2) + (a.toPair.1 * b.toPair.1) * c.toPair.2 =
        a.toPair.2 + a.toPair.1 * (b.toPair.2 + b.toPair.1 * c.toPair.2)
      ring
  one_mul a := by
    apply RealAffineGroup.ext
    ext
    · exact one_mul _
    · change (0 : ℝ) + 1 * a.toPair.2 = a.toPair.2
      ring
  mul_one a := by
    apply RealAffineGroup.ext
    ext
    · exact mul_one _
    · change a.toPair.2 + a.toPair.1 * 0 = a.toPair.2
      ring
  inv_mul_cancel a := by
    apply RealAffineGroup.ext
    ext
    · exact inv_mul_cancel₀ a.scale_ne_zero
    · change -a.toPair.1⁻¹ * a.toPair.2 + a.toPair.1⁻¹ * a.toPair.2 = 0
      ring

@[simp] theorem one_toPair : ((1 : RealAffineGroup).toPair) = (1, 0) := rfl

@[simp] theorem mul_toPair (g h : RealAffineGroup) :
    (g * h).toPair = (g.toPair.1 * h.toPair.1, g.toPair.2 + g.toPair.1 * h.toPair.2) := rfl

@[simp] theorem inv_toPair (g : RealAffineGroup) :
    g⁻¹.toPair = (g.toPair.1⁻¹, -g.toPair.1⁻¹ * g.toPair.2) := rfl

instance : Nontrivial RealAffineGroup :=
  ⟨⟨⟨(2, 0), by norm_num⟩, 1, fun h ↦ by
    have := congrArg (fun x : RealAffineGroup ↦ x.toPair.1) h
    norm_num at this⟩⟩

instance : TopologicalSpace RealAffineGroup :=
  TopologicalSpace.induced toPair inferInstance

private lemma toPair_injective : Function.Injective toPair := fun _ _ h ↦ RealAffineGroup.ext h

private lemma isOpen_range_toPair : IsOpen (Set.range toPair) := by
  have heq : Set.range toPair = {p : ℝ × ℝ | 0 < p.1} := by
    ext p
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.fst_pos, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩
  rw [heq]
  exact isOpen_lt continuous_const continuous_fst

/-- The coordinate inclusion `toPair : RealAffineGroup → ℝ × ℝ` is an open embedding. -/
lemma isOpenEmbedding_toPair : Topology.IsOpenEmbedding toPair :=
  ⟨⟨⟨rfl⟩, toPair_injective⟩, isOpen_range_toPair⟩

instance : T2Space RealAffineGroup := isOpenEmbedding_toPair.isEmbedding.t2Space

instance : LocallyCompactSpace RealAffineGroup :=
  isOpenEmbedding_toPair.locallyCompactSpace

noncomputable instance : ChartedSpace (ℝ × ℝ) RealAffineGroup :=
  isOpenEmbedding_toPair.singletonChartedSpace

noncomputable instance : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ RealAffineGroup :=
  isOpenEmbedding_toPair.isManifold_singleton

noncomputable instance : LieGroup 𝓘(ℝ, ℝ × ℝ) ∞ RealAffineGroup where
  contMDiff_mul := by
    have hfun : (fun p : RealAffineGroup × RealAffineGroup ↦ p.1 * p.2) =
        (isOpenEmbedding_toPair.toOpenPartialHomeomorph toPair).symm ∘
          (toPair ∘ fun p : RealAffineGroup × RealAffineGroup ↦ p.1 * p.2) := by
      ext p
      · exact (congrArg (fun x : RealAffineGroup ↦ x.toPair.1)
          (isOpenEmbedding_toPair.toOpenPartialHomeomorph_left_inv (x := p.1 * p.2))).symm
      · exact (congrArg (fun x : RealAffineGroup ↦ x.toPair.2)
          (isOpenEmbedding_toPair.toOpenPartialHomeomorph_left_inv (x := p.1 * p.2))).symm
    rw [hfun]
    have hcomp :
        (toPair ∘ fun p : RealAffineGroup × RealAffineGroup ↦ p.1 * p.2) =
          (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.1 * q.2.1, q.1.2 + q.1.1 * q.2.2)) ∘
            (fun p : RealAffineGroup × RealAffineGroup ↦ (p.1.toPair, p.2.toPair)) := by
      ext p <;> simp
    have hsmooth : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (toPair ∘ fun p : RealAffineGroup × RealAffineGroup ↦ p.1 * p.2) := by
      rw [hcomp]
      have hpair : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞
          (fun p : RealAffineGroup × RealAffineGroup ↦ (p.1.toPair, p.2.toPair)) :=
        ((contMDiff_isOpenEmbedding isOpenEmbedding_toPair).comp contMDiff_fst).prodMk_space
          ((contMDiff_isOpenEmbedding isOpenEmbedding_toPair).comp contMDiff_snd)
      refine ContMDiff.comp ?_ hpair
      rw [contMDiff_iff_contDiff]
      fun_prop
    exact (contMDiffOn_isOpenEmbedding_symm isOpenEmbedding_toPair).comp_contMDiff hsmooth
      fun p ↦ Set.mem_range_self _
  contMDiff_inv := by
    have hfun : (fun g : RealAffineGroup ↦ g⁻¹) =
        (isOpenEmbedding_toPair.toOpenPartialHomeomorph toPair).symm ∘
          (toPair ∘ fun g : RealAffineGroup ↦ g⁻¹) := by
      ext g
      · exact (congrArg (fun x : RealAffineGroup ↦ x.toPair.1)
          (isOpenEmbedding_toPair.toOpenPartialHomeomorph_left_inv (x := g⁻¹))).symm
      · exact (congrArg (fun x : RealAffineGroup ↦ x.toPair.2)
          (isOpenEmbedding_toPair.toOpenPartialHomeomorph_left_inv (x := g⁻¹))).symm
    rw [hfun]
    have hcomp : (toPair ∘ fun g : RealAffineGroup ↦ g⁻¹) =
        (fun q : ℝ × ℝ ↦ (q.1⁻¹, -q.1⁻¹ * q.2)) ∘ toPair := by
      ext g <;> simp
    have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        (toPair ∘ fun g : RealAffineGroup ↦ g⁻¹) := by
      rw [hcomp]
      intro g
      refine ContMDiffAt.comp g ?_ ((contMDiff_isOpenEmbedding isOpenEmbedding_toPair) g)
      rw [contMDiffAt_iff_contDiffAt]
      exact ((contDiffAt_inv ℝ g.scale_ne_zero).comp g.toPair contDiffAt_fst).prodMk
        ((((contDiffAt_inv ℝ g.scale_ne_zero).comp g.toPair contDiffAt_fst).neg).mul
          contDiffAt_snd)
    exact (contMDiffOn_isOpenEmbedding_symm isOpenEmbedding_toPair).comp_contMDiff hsmooth
      fun g ↦ Set.mem_range_self _

instance : IsTopologicalGroup RealAffineGroup :=
  topologicalGroup_of_lieGroup 𝓘(ℝ, ℝ × ℝ) ∞

private lemma hasMFDerivAt_toPair :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toPair 1 (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
  refine ⟨(isOpenEmbedding_toPair.continuous).continuousAt, ?_⟩
  rw [𝓘(ℝ, ℝ × ℝ).range_eq_univ, hasFDerivWithinAt_univ]
  refine (hasFDerivAt_id (1, 0)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpenEmbedding_toPair.toOpenPartialHomeomorph toPair).open_target.mem_nhds
    ⟨1, Set.mem_univ 1, one_toPair⟩] with q hq
  simp only [Function.comp_def, mfld_simps]
  exact isOpenEmbedding_toPair.toOpenPartialHomeomorph_right_inv _ (by simpa using hq)

/-- Explicit formula for the tangent adjoint map of `RealAffineGroup` in coordinates `(ℝ × ℝ)`:
`tangentAd (a, b) (ξ, η) = (ξ, a * η - b * ξ)`. -/
theorem tangentAd_apply_eq (g : RealAffineGroup)
    (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) :
    (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g v : ℝ × ℝ) =
      (v.1, g.toPair.1 * v.2 - g.toPair.2 * v.1) := by
  let _ : LieGroup 𝓘(ℝ, ℝ × ℝ) 1 RealAffineGroup :=
    LieGroup.of_le (I := 𝓘(ℝ, ℝ × ℝ)) (G := RealAffineGroup) (m := 1) (n := ∞) (by simp)
  let _ : BoundarylessManifold 𝓘(ℝ, ℝ × ℝ) RealAffineGroup := ContMDiffMul.boundarylessManifold
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, g.toPair.1 * q.2 + (1 - q.1) * g.toPair.2)
  have hconj : toPair ∘ (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g) =
      φ ∘ toPair := by
    ext x
    · dsimp [φ]
      simp only [TauCeti.Lie.conjDiffeomorph_apply, mul_toPair, inv_toPair]
      have h0 : g.toPair.1 ≠ 0 := g.scale_ne_zero
      change g.toPair.1 * x.toPair.1 * g.toPair.1⁻¹ = x.toPair.1
      field_simp [h0]
    · dsimp [φ]
      simp only [TauCeti.Lie.conjDiffeomorph_apply, mul_toPair, inv_toPair]
      have h0 : g.toPair.1 ≠ 0 := g.scale_ne_zero
      change g.toPair.2 + g.toPair.1 * x.toPair.2 +
        g.toPair.1 * x.toPair.1 * (-g.toPair.1⁻¹ * g.toPair.2) =
        g.toPair.1 * x.toPair.2 + (1 - x.toPair.1) * g.toPair.2
      field_simp [h0]
      ring
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (g.toPair.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - g.toPair.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hL_apply : ∀ u : ℝ × ℝ, L u = (u.1, g.toPair.1 * u.2 - g.toPair.2 * u.1) := fun u ↦ by
    simp [L, sub_eq_add_neg, mul_comm]
  have hφ_eq : φ = fun q ↦ L q + (0, g.toPair.2) := by
    ext q
    · simp [φ, hL_apply]
    · simp [φ, hL_apply]
      ring
  have hφ_deriv : HasFDerivAt φ L (toPair (1 : RealAffineGroup)) :=
    hφ_eq ▸ L.hasFDerivAt.add_const (0, g.toPair.2)
  have htoPair1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toPair
      ((TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g) 1)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    have h1 : (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g) 1 = 1 := by
      simp [TauCeti.Lie.conjDiffeomorph_apply]
    rw [h1]
    exact hasMFDerivAt_toPair
  have htoPair_conj : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (toPair ∘ TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g) 1
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g) 1)) := by
    have hc2 := ((TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g).mdifferentiable
      (by simp) (1 : RealAffineGroup)).hasMFDerivAt
    exact HasMFDerivAt.comp (1 : RealAffineGroup) htoPair1 hc2
  have hφ_toPair : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (φ ∘ toPair) 1
      (L.comp (ContinuousLinearMap.id ℝ (ℝ × ℝ))) :=
    hφ_deriv.hasMFDerivAt.comp (1 : RealAffineGroup) hasMFDerivAt_toPair
  rw [hconj] at htoPair_conj
  have hmf := htoPair_conj.mfderiv.symm.trans hφ_toPair.mfderiv
  have hv' : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g) 1 v : ℝ × ℝ) = L (v : ℝ × ℝ) := by
    have hv := DFunLike.congr_fun hmf v
    let y : ℝ × ℝ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g) 1 v
    let x : ℝ × ℝ := v
    change ContinuousLinearMap.id ℝ (ℝ × ℝ) y = L (ContinuousLinearMap.id ℝ (ℝ × ℝ) x) at hv
    rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at hv
    exact hv
  have hadj : (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g v : ℝ × ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g) 1 v := by
    rw [TauCeti.Lie.tangentAd_apply, TauCeti.Lie.adjointContinuousLinearMap_apply]
  change (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g v : ℝ × ℝ) = _
  rw [hadj, hv', hL_apply (v : ℝ × ℝ)]

private noncomputable def basisFinTwo :
    Module.Basis (Fin 2) ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) :=
  (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)

private lemma basisFinTwo_zero :
    (basisFinTwo 0 : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) = ((1, 0) : ℝ × ℝ) := by
  change LinearEquiv.finTwoArrow ℝ ℝ (Pi.basisFun ℝ (Fin 2) 0) = (1, 0)
  ext <;> simp

private lemma basisFinTwo_one :
    (basisFinTwo 1 : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) = ((0, 1) : ℝ × ℝ) := by
  change LinearEquiv.finTwoArrow ℝ ℝ (Pi.basisFun ℝ (Fin 2) 1) = (0, 1)
  ext <;> simp

private lemma basisFinTwo_repr_zero (u : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) :
    basisFinTwo.repr u 0 = (u : ℝ × ℝ).1 := rfl

private lemma basisFinTwo_repr_one (u : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) :
    basisFinTwo.repr u 1 = (u : ℝ × ℝ).2 := rfl

/-- On `RealAffineGroup`, the modular character of a pure scaling `(a, 0)` equals `a`. -/
theorem modularCharacter_scale_eq {a : ℝ} (ha : 0 < a) :
    (Measure.modularCharacter (⟨(a, 0), ha⟩ : RealAffineGroup) : ℝ) = a := by
  let g : RealAffineGroup := ⟨(a, 0), ha⟩
  rw [modularCharacter_eq_abs_det_tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g,
    ← LinearMap.det_toMatrix basisFinTwo]
  have hmat : LinearMap.toMatrix basisFinTwo basisFinTwo
      (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g).toLinearMap = Matrix.of ![![1, 0], ![0, a]] := by
    ext i j
    revert i j
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [LinearMap.toMatrix_apply, basisFinTwo_zero, basisFinTwo_repr_zero]
        exact congrArg Prod.fst
          (tangentAd_apply_eq g ((1, 0) : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup))
      · rw [LinearMap.toMatrix_apply, basisFinTwo_one, basisFinTwo_repr_zero]
        exact congrArg Prod.fst
          (tangentAd_apply_eq g ((0, 1) : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup))
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [LinearMap.toMatrix_apply, basisFinTwo_zero, basisFinTwo_repr_one]
        simpa [g] using congrArg Prod.snd
          (tangentAd_apply_eq g ((1, 0) : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup))
      · rw [LinearMap.toMatrix_apply, basisFinTwo_one, basisFinTwo_repr_one]
        simpa [g] using congrArg Prod.snd
          (tangentAd_apply_eq g ((0, 1) : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup))
  rw [hmat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, sub_zero, one_mul]
  exact abs_of_pos ha

/-- The two-dimensional affine Lie group `RealAffineGroup` is not unimodular as a locally compact
topological group. -/
theorem not_isUnimodularGroup : ¬ MeasureTheory.IsUnimodularGroup RealAffineGroup := by
  intro huni
  have h := congrArg NNReal.toReal (huni ⟨(2, 0), by norm_num⟩)
  rw [modularCharacter_scale_eq (by norm_num : (0 : ℝ) < 2), NNReal.coe_one] at h
  norm_num at h

/-- The tangent Lie algebra of `RealAffineGroup` is not algebraically unimodular. -/
theorem not_isUnimodular_groupLieAlgebra :
    ¬ LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) := by
  intro h
  let X₁ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup := ((1, 0) : ℝ × ℝ)
  let X₂ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup := ((0, 1) : ℝ × ℝ)
  have htr : LinearMap.trace ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup)
      (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) X₁) = 0 :=
    LieAlgebra.trace_ad_eq_zero ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) X₁
  let _ : BoundarylessManifold 𝓘(ℝ, ℝ × ℝ) RealAffineGroup := ContMDiffMul.boundarylessManifold
  have had_eq : ∀ v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup,
      (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) X₁ v : ℝ × ℝ) = (0, v.2) := by
    intro v
    have hmv := TauCeti.Lie.mvfderiv_tangentAd_apply_one
      (I := 𝓘(ℝ, ℝ × ℝ)) (G := RealAffineGroup) X₁ v
    let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (v.1, q.1 * v.2 - q.2 * v.1)
    have hfun : (fun g : RealAffineGroup ↦ show ℝ × ℝ from
        TauCeti.Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g v) = φ ∘ toPair := by
      ext g
      · exact (congrArg Prod.fst (tangentAd_apply_eq g v))
      · exact (congrArg Prod.snd (tangentAd_apply_eq g v))
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
        (v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ - v.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL_apply : ∀ q : ℝ × ℝ, L q = (0, q.1 * v.2 - q.2 * v.1) := fun q ↦ by
      simp [L, sub_eq_add_neg, mul_comm]
    have hφ_eq : φ = fun q ↦ L q + (v.1, 0) := by
      ext q <;> simp [φ, hL_apply]
    have hφ_deriv : HasFDerivAt φ L (1, 0) := hφ_eq ▸ L.hasFDerivAt.add_const (v.1, 0)
    have hcomp := hφ_deriv.hasMFDerivAt.comp (1 : RealAffineGroup) hasMFDerivAt_toPair
    have hmvf : mvfderiv 𝓘(ℝ, ℝ × ℝ) (φ ∘ toPair) 1 (X₁ : ℝ × ℝ) = (0, v.2) := by
      change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (φ ∘ toPair) 1) (X₁ : ℝ × ℝ) = (0, v.2)
      rw [hcomp.mfderiv]
      change L (ContinuousLinearMap.id ℝ (ℝ × ℝ) (1, 0)) = (0, v.2)
      rw [ContinuousLinearMap.id_apply, hL_apply]
      simp
    have hmv' : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun g : RealAffineGroup ↦ show ℝ × ℝ from
        TauCeti.Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g v) 1 (X₁ : ℝ × ℝ) =
        ((LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) X₁ v :
          GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) : ℝ × ℝ) := hmv
    rw [← hmv', hfun, hmvf]
  rw [LinearMap.trace_eq_matrix_trace ℝ basisFinTwo, Matrix.trace, Fin.sum_univ_two] at htr
  have h00 : LinearMap.toMatrix basisFinTwo basisFinTwo
      (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) X₁) 0 0 = 0 := by
    rw [LinearMap.toMatrix_apply, basisFinTwo_zero, basisFinTwo_repr_zero]
    change (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) X₁ X₁ : ℝ × ℝ).1 = 0
    rw [had_eq X₁]
  have h11 : LinearMap.toMatrix basisFinTwo basisFinTwo
      (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) X₁) 1 1 = 1 := by
    rw [LinearMap.toMatrix_apply, basisFinTwo_one, basisFinTwo_repr_one]
    change (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) X₁ X₂ : ℝ × ℝ).2 = 1
    rw [had_eq X₂]
  rw [Matrix.diag_apply, Matrix.diag_apply, h00, h11, zero_add] at htr
  exact one_ne_zero htr

/-- The derivation Lie algebra of `RealAffineGroup` is not algebraically unimodular. -/
theorem not_isUnimodular_leftInvariantDerivation :
    ¬ LieAlgebra.IsUnimodular ℝ (LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) RealAffineGroup) := by
  let _ : BoundarylessManifold 𝓘(ℝ, ℝ × ℝ) RealAffineGroup := ContMDiffMul.boundarylessManifold
  intro h
  exact not_isUnimodular_groupLieAlgebra
    ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, ℝ × ℝ)) (G := RealAffineGroup)
      BoundarylessManifold.isInteriorPoint).isUnimodular_iff.mp h)

end RealAffineGroup

end Witnesses

end LieGroup
