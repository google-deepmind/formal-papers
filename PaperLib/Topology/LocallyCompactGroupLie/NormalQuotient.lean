/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient

import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Classification
import TauCeti.Geometry.Lie.Exponential.Product.Chart
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TauCeti.Geometry.Lie.Tangent.LeftInvariantDerivation
import TauCeti.Geometry.Manifold.Algebra.TypeTags
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Gluing.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.Module.Submodule

/-!
# Smooth Dimension, Closed Normal Lie Quotients, and 1-Dimensional Connected Lie Groups

This module develops the intrinsic smooth dimension invariant `TopologicalGroup.lieDim`,
second-countability of almost-connected Lie groups, Cartan's closed-normal-subgroup quotient
theorem with dimension additivity, and the topological-group classification of $1$-dimensional
connected real Lie groups under standard Lean axioms.

## Main declarations

* `TopologicalGroup.lieDim`, `TopologicalGroup.lieDim_of_lieGroup`,
  `TopologicalGroup.lieDim_eq_of_hasSmoothRealLieStructure`, `TopologicalGroup.lieDim_congr`:
  intrinsic smooth dimension, uniqueness via automatic smoothness, and invariance under `≃ₜ*`.
* `TopologicalGroup.lieDim_eq_zero_iff_discreteTopology`, `TopologicalGroup.lieDim_openSubgroup`,
  `TopologicalGroup.lieDim_prod`, `TopologicalGroup.lieDim_subgroup_le`,
  `TopologicalGroup.eq_top_of_isClosed_connected_lieDim_eq`: permanence properties of `lieDim`.
* `TopologicalGroup.IsFiniteDimRealLieGroup.secondCountableTopology_of_isAlmostConnected`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.secondCountableTopology_of_connected`:
  second-countability of almost-connected and connected finite-dimensional real Lie groups.
* `TopologicalGroup.IsFiniteDimRealLieGroup.quotient_normal`,
  `TopologicalGroup.lieDim_eq_add_quotient`,
  `TopologicalGroup.exists_continuous_localSection_quotient`: Cartan's closed-normal-subgroup
  quotient theorem, `lieDim G = lieDim H + lieDim (G ⧸ H)`, and local continuous sections.
* `TopologicalGroup.nonempty_continuousMulEquiv_real_or_circle_of_lieDim_eq_one`: classification
  of $1$-dimensional connected real Lie groups up to `≃ₜ*`.

## References

* Takashi Satomi, *Inequality on the optimal constant of Young's convolution inequality for
  locally compact groups and their closed subgroups*, arXiv:2302.01084 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise Topology

namespace TopologicalGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private theorem finiteDim_lieAlg (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] :
    FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
  finiteDimensional_leftInvariantDerivation
    (ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : G))

private theorem finrank_lieAlg (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] :
    Module.finrank ℝ (LeftInvariantDerivation (𝓡 d) G) = d := by
  simpa [finrank_euclideanSpace] using
    finrank_leftInvariantDerivation_eq_modelVectorSpace
      (ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : G))

/-- Intrinsic smooth dimension of a group `G` equipped with a topology: the natural number `d` for
which `G` admits a Hausdorff $d$-dimensional smooth real Lie group structure when
`IsFiniteDimRealLieGroup G` holds, and `0` otherwise. -/
noncomputable def lieDim (G : Type*) [Group G] [TopologicalSpace G] : ℕ := by
  classical
  exact if h : IsFiniteDimRealLieGroup G then h.2.choose else 0

/-- Definitional characterization of `TopologicalGroup.lieDim`. -/
lemma lieDim_def (G : Type*) [Group G] [TopologicalSpace G]
    [Decidable (IsFiniteDimRealLieGroup G)] :
    lieDim G = if h : IsFiniteDimRealLieGroup G then h.2.choose else 0 := by
  unfold lieDim; congr!

/-- Outside `IsFiniteDimRealLieGroup`, `lieDim G` defaults to `0`. -/
theorem lieDim_eq_zero_of_not_isFiniteDimRealLieGroup {G : Type*} [Group G]
    [TopologicalSpace G] (h : ¬ IsFiniteDimRealLieGroup G) :
    lieDim G = 0 := by
  classical
  rw [lieDim_def]; split_ifs; rfl

private theorem finrank_eq_of_continuousMulEquiv {E₁ G₁ E₂ G₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁] [ChartedSpace E₁ G₁] [LieGroup 𝓘(ℝ, E₁) ∞ G₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂] [ChartedSpace E₂ G₂] [LieGroup 𝓘(ℝ, E₂) ∞ G₂]
    (e : G₁ ≃ₜ* G₂) : Module.finrank ℝ E₁ = Module.finrank ℝ E₂ := by
  let φ := (⟨e.toMulEquiv.toMonoidHom, e.continuous⟩ : G₁ →ₜ* G₂).toContMDiffMonoidMorphism
    𝓘(ℝ, E₁) 𝓘(ℝ, E₂)
  let ψ := (⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩ :
    G₂ →ₜ* G₁).toContMDiffMonoidMorphism 𝓘(ℝ, E₂) 𝓘(ℝ, E₁)
  have hψφ : ψ.comp φ = ContMDiffMonoidMorphism.id := DFunLike.ext _ _ fun x ↦ by
    simp only [φ, ψ, ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
      ContinuousMonoidHom.coe_toContMDiffMonoidMorphism, ContMDiffMonoidMorphism.coe_id, id_eq]
    exact e.symm_apply_apply x
  have hφψ : φ.comp ψ = ContMDiffMonoidMorphism.id := DFunLike.ext _ _ fun y ↦ by
    simp only [φ, ψ, ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
      ContinuousMonoidHom.coe_toContMDiffMonoidMorphism, ContMDiffMonoidMorphism.coe_id, id_eq]
    exact e.apply_symm_apply y
  have hL₁ : (lieMap ψ).comp (lieMap φ) = 1 := by rw [← lieMap_comp, hψφ, lieMap_id]
  have hL₂ : (lieMap φ).comp (lieMap ψ) = 1 := by rw [← lieMap_comp, hφψ, lieMap_id]
  let equiv : LeftInvariantDerivation 𝓘(ℝ, E₁) G₁ ≃ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, E₂) G₂ :=
    { toLinearMap := (lieMap φ).toLinearMap, invFun := lieMap ψ
      left_inv := fun X ↦ LieHom.congr_fun hL₁ X, right_inv := fun Y ↦ LieHom.congr_fun hL₂ Y }
  rw [← finrank_leftInvariantDerivation_eq_modelVectorSpace
        (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, E₁)) (n := ∞) (by simp) (1 : G₁)),
      ← finrank_leftInvariantDerivation_eq_modelVectorSpace
        (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, E₂)) (n := ∞) (by simp) (1 : G₂))]
  exact equiv.finrank_eq

/-- For any Hausdorff smooth real Lie group `G` modeled on a finite-dimensional real normed space
`E`, `lieDim G` equals `Module.finrank ℝ E`. -/
theorem lieDim_of_lieGroup {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [cs : ChartedSpace E G] [hLie : LieGroup 𝓘(ℝ, E) ∞ G] :
    lieDim G = Module.finrank ℝ E := by
  classical
  have hG : IsFiniteDimRealLieGroup G := isFiniteDimRealLieGroup_of_lieGroup (E := E)
  rw [lieDim_def]; split_ifs
  obtain ⟨cs₀, hLie₀⟩ := hG.2.choose_spec
  have hLie₀' : (let _ := cs₀; LieGroup (𝓡 hG.2.choose) ∞ G) :=
    (hasSmoothRealLieStructure_iff _ _ _).mp hLie₀
  simpa [finrank_euclideanSpace] using @finrank_eq_of_continuousMulEquiv
    (EuclideanSpace ℝ (Fin hG.2.choose)) G E G
    inferInstance inferInstance inferInstance _ _ inferInstance cs₀ hLie₀' inferInstance
    inferInstance inferInstance _ _ inferInstance cs hLie (ContinuousMulEquiv.refl G)

/-- **Uniqueness of smooth dimension**: any explicit $d$-dimensional smooth real Lie group
structure on a Hausdorff topological group `G` forces `lieDim G = d`. -/
theorem lieDim_eq_of_hasSmoothRealLieStructure {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G] {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : HasSmoothRealLieStructure d G cs) : lieDim G = d := by
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hG
  simpa [finrank_euclideanSpace] using lieDim_of_lieGroup (E := EuclideanSpace ℝ (Fin d)) (G := G)

/-- Every `IsFiniteDimRealLieGroup` admits an explicit smooth real Lie group structure of
dimension `lieDim G`. -/
theorem IsFiniteDimRealLieGroup.exists_hasSmoothRealLieStructure_lieDim {G : Type*} [Group G]
    [TopologicalSpace G] (hG : IsFiniteDimRealLieGroup G) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin (lieDim G))) G,
      HasSmoothRealLieStructure (lieDim G) G cs := by
  classical
  have hd : lieDim G = hG.2.choose := by rw [lieDim_def]; split_ifs; rfl
  exact hd ▸ hG.2.choose_spec

/-- Invariance of `lieDim` under continuous multiplicative equivalences `e : G ≃ₜ* H`. -/
theorem lieDim_congr {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) : lieDim G = lieDim H := by
  by_cases hG : IsFiniteDimRealLieGroup G
  · have hH : IsFiniteDimRealLieGroup H := hG.of_continuousMulEquiv e.symm
    obtain ⟨hT2G, d, cs, hLie⟩ := hG
    have _ := hT2G; have _ := hH.t2Space
    rw [lieDim_eq_of_hasSmoothRealLieStructure hLie,
      lieDim_eq_of_hasSmoothRealLieStructure (hLie.of_continuousMulEquiv e.symm)]
  · rw [lieDim_eq_zero_of_not_isFiniteDimRealLieGroup hG,
      lieDim_eq_zero_of_not_isFiniteDimRealLieGroup fun hh ↦ hG (hh.of_continuousMulEquiv e)]

/-- Every discrete group has smooth dimension `0`. -/
@[simp, grind =]
theorem lieDim_of_discreteTopology {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : lieDim G = 0 :=
  lieDim_eq_of_hasSmoothRealLieStructure (hasSmoothRealLieStructure_discrete G)

/-- Every subsingleton group has smooth dimension `0`. -/
theorem lieDim_subsingleton {G : Type*} [Group G] [TopologicalSpace G] [Subsingleton G] :
    lieDim G = 0 := lieDim_of_discreteTopology

/-- A finite-dimensional real Lie group has smooth dimension `0` if and only if it carries the
discrete topology. -/
theorem lieDim_eq_zero_iff_discreteTopology {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) : lieDim G = 0 ↔ DiscreteTopology G := by
  refine ⟨fun hd ↦ ?_, fun h ↦ by have _ := h; exact lieDim_of_discreteTopology⟩
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2
  obtain rfl : d = 0 := by rw [← lieDim_eq_of_hasSmoothRealLieStructure hLie, hd]
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  let e := cs.chartAt x
  have hx : x ∈ e.source := cs.mem_chart_source x
  have hsingle : ({x} : Set G) = e.source ∩ e ⁻¹' {e x} := by
    ext y; simp only [mem_singleton_iff, mem_inter_iff, mem_preimage]
    refine ⟨?_, fun ⟨hy, _⟩ ↦ e.injOn hy hx (Subsingleton.elim (e y) (e x))⟩
    rintro rfl; exact ⟨hx, rfl⟩
  rw [hsingle]
  exact e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_discrete _)

/-- A connected finite-dimensional real Lie group of smooth dimension `0` is trivial. -/
theorem subsingleton_of_lieDim_eq_zero_of_connected {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] (hd : lieDim G = 0) :
    Subsingleton G := by
  have _ : DiscreteTopology G := (lieDim_eq_zero_iff_discreteTopology hG).mp hd
  exact subsingleton_of_preconnected_totallyDisconnected

/-- Every open subgroup of a finite-dimensional real Lie group has the same smooth dimension as
the ambient group. -/
theorem lieDim_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) (U : OpenSubgroup G) : lieDim U = lieDim G := by
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2
  rw [lieDim_eq_of_hasSmoothRealLieStructure hLie,
    lieDim_eq_of_hasSmoothRealLieStructure (hLie.openSubgroup U)]

/-- Smooth dimension is additive over finite products of finite-dimensional real Lie groups. -/
theorem lieDim_prod {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hG : IsFiniteDimRealLieGroup G) (hH : IsFiniteDimRealLieGroup H) :
    lieDim (G × H) = lieDim G + lieDim H := by
  obtain ⟨hT2G, d₁, cs₁, hLie₁⟩ := hG
  obtain ⟨hT2H, d₂, cs₂, hLie₂⟩ := hH
  have _ := hT2G; have _ := hT2H; let _ := cs₁; let _ := cs₂
  have _ : LieGroup (𝓡 d₁) ∞ G := (hasSmoothRealLieStructure_iff d₁ G cs₁).mp hLie₁
  have _ : LieGroup (𝓡 d₂) ∞ H := (hasSmoothRealLieStructure_iff d₂ H cs₂).mp hLie₂
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) (G × H) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin d₁)) G (EuclideanSpace ℝ (Fin d₂)) H
  have _ : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ∞ (G × H) := by
    have h : LieGroup ((𝓡 d₁).prod (𝓡 d₂)) ∞ (G × H) := inferInstance
    rwa [← modelWithCornersSelf_prod] at h
  rw [lieDim_eq_of_hasSmoothRealLieStructure hLie₁,
    lieDim_eq_of_hasSmoothRealLieStructure hLie₂,
    lieDim_of_lieGroup (E := EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) (G := G × H)]
  simp [Module.finrank_prod, finrank_euclideanSpace]

/-- `Multiplicative ℝ` is a finite-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_multiplicative_real :
    IsFiniteDimRealLieGroup (Multiplicative ℝ) :=
  isFiniteDimRealLieGroup_of_lieGroup (E := ℝ) (G := Multiplicative ℝ)

/-- `Multiplicative ℝ` has smooth dimension `1`. -/
@[simp, grind =]
theorem lieDim_multiplicative_real : lieDim (Multiplicative ℝ) = 1 := by
  simpa using lieDim_of_lieGroup (E := ℝ) (G := Multiplicative ℝ)

/-- `Multiplicative (EuclideanSpace ℝ (Fin d))` has smooth dimension `d`. -/
theorem lieDim_multiplicative_euclideanSpace (d : ℕ) :
    lieDim (Multiplicative (EuclideanSpace ℝ (Fin d))) = d :=
  lieDim_eq_of_hasSmoothRealLieStructure
    ((hasSmoothRealLieStructure_iff d (Multiplicative (EuclideanSpace ℝ (Fin d)))
      inferInstance).mpr inferInstance)

/-- `Circle` has smooth dimension `1`. -/
@[simp, grind =]
theorem lieDim_circle : lieDim Circle = 1 :=
  lieDim_eq_of_hasSmoothRealLieStructure
    ((hasSmoothRealLieStructure_iff 1 Circle inferInstance).mpr inferInstance)

private theorem lieDim_closed_subgroup_and_ambient {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G] {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hLie : HasSmoothRealLieStructure d G cs) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    let _ := cs
    have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hLie
    lieDim G = d ∧ Module.finrank ℝ (LeftInvariantDerivation (𝓡 d) G) = d ∧
      lieDim H =
        Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) H).toSubmodule := by
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hLie
  let data := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓡 d) hH
  let _ := data.chartedSpace; have _ := data.lieGroup
  exact ⟨lieDim_eq_of_hasSmoothRealLieStructure hLie, finrank_lieAlg d G,
    lieDim_of_lieGroup (E := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) H).toSubmodule)
      (G := H)⟩

/-- Monotonicity of smooth dimension for closed subgroups of a finite-dimensional real Lie
group. -/
theorem lieDim_subgroup_le {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    lieDim H ≤ lieDim G := by
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2; let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hLie
  let _ := finiteDim_lieAlg d G
  obtain ⟨hG_dim, hfr, hH_dim⟩ := lieDim_closed_subgroup_and_ambient hLie hH
  have hle := Submodule.finrank_le (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) H).toSubmodule
  omega

/-- Any closed subgroup `H` of a connected finite-dimensional real Lie group `G` having the same
smooth dimension as `G` equals `⊤`. -/
theorem eq_top_of_isClosed_connected_lieDim_eq {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hdim : lieDim H = lieDim G) : H = ⊤ := by
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2; let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hLie
  let _ := finiteDim_lieAlg d G
  obtain ⟨hG_dim, hfr, hH_dim⟩ := lieDim_closed_subgroup_and_ambient hLie hH
  have hsub_top : (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) H).toSubmodule = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq; omega
  have hlie_le : TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (⊤ : Subgroup G) ≤
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) H := fun X _ ↦
    (LieSubalgebra.mem_toSubmodule _).mp (by rw [hsub_top]; exact Submodule.mem_top)
  exact top_unique (TauCeti.Lie.le_of_lieSubalgebraOfSubgroup_le (I := 𝓡 d)
    isClosed_univ (by simpa using isPreconnected_univ) hH hlie_le)

/-- Every almost-connected finite-dimensional real Lie group has a second-countable topology. -/
theorem IsFiniteDimRealLieGroup.secondCountableTopology_of_isAlmostConnected {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFiniteDimRealLieGroup G) (hAC : IsAlmostConnected G) : SecondCountableTopology G := by
  obtain ⟨hT2, d, cs, _⟩ := hG
  have _ := hT2; let _ := cs
  have _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have _ : SigmaCompactSpace G := sigmaCompactSpace_of_isAlmostConnected hAC
  have hnhds : (𝓝 (1 : G)).IsCountablyGenerated := by
    rw [← (cs.chartAt 1).symm_map_nhds_eq (cs.mem_chart_source 1)]
    exact Filter.map.isCountablyGenerated _ _
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have _ : (uniformity G).IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
  have _ : MetrizableSpace G := UniformSpace.metrizableSpace
  exact inferInstance

/-- Every connected finite-dimensional real Lie group has a second-countable topology. -/
theorem IsFiniteDimRealLieGroup.secondCountableTopology_of_connected {G : Type*}
    [Group G] [TopologicalSpace G] (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] :
    SecondCountableTopology G := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  exact hG.secondCountableTopology_of_isAlmostConnected (isAlmostConnected_of_preconnectedSpace G)

private theorem exists_opens_lift_contMDiffAt {E H M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : TopologicalSpace.Opens F) (u₀ : U) {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) ∞ f x) (hx : f x ∈ U) :
    ∃ T : M → U, ContMDiffAt I 𝓘(ℝ, F) ∞ T x ∧ Subtype.val ∘ T =ᶠ[𝓝 x] f := by
  classical
  let T : M → U := fun y ↦ if hy : f y ∈ U then ⟨f y, hy⟩ else u₀
  have hnhds : f ⁻¹' (U : Set F) ∈ 𝓝 x := hf.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hx)
  have hev : Subtype.val ∘ T =ᶠ[𝓝 x] f := by
    filter_upwards [hnhds] with y hy
    have hy' : f y ∈ U := hy
    change (if h : f y ∈ U then (⟨f y, h⟩ : U) else u₀).val = f y
    split_ifs; rfl
  exact ⟨T, (ContMDiffAt.subtypeVal_comp_iff U T x).mp (hf.congr_of_eventuallyEq hev), hev⟩

private theorem exists_quotient_slice_data {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) :
    ∃ (q : Submodule ℝ (LeftInvariantDerivation (𝓡 d) G)),
      IsCompl (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) H).toSubmodule q ∧
      ∃ (U₀ : TopologicalSpace.Opens q) (uZero : U₀) (W : Set G) (ρ : G → q),
        (uZero : q) = 0 ∧
        IsOpenEmbedding (fun u : U₀ ↦ (QuotientGroup.mk' H)
          (lieExp (I := 𝓡 d) ((u.val : q) : LeftInvariantDerivation (𝓡 d) G))) ∧
        IsOpen W ∧
        (∀ u : U₀, lieExp (I := 𝓡 d) ((u.val : q) : LeftInvariantDerivation (𝓡 d) G) ∈ W ∧
          ρ (lieExp (I := 𝓡 d) ((u.val : q) : LeftInvariantDerivation (𝓡 d) G)) = u.val) ∧
        ContMDiffOn (𝓡 d) 𝓘(ℝ, q) ∞ ρ W ∧
        (∀ x ∈ W, (QuotientGroup.mk' H)
          (lieExp (I := 𝓡 d) ((ρ x : q) : LeftInvariantDerivation (𝓡 d) G)) =
          QuotientGroup.mk' H x) := by
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ 𝔤 := finiteDim_lieAlg d G
  let p : Submodule ℝ 𝔤 := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) H).toSubmodule
  obtain ⟨q, hpq⟩ := Submodule.exists_isCompl p
  obtain ⟨ε, hε, hsep⟩ :=
    TauCeti.Lie.exists_pos_forall_norm_lt_lieExp_mem_iff_eq_zero_of_disjoint
      (I := 𝓡 d) hH q hpq.disjoint.symm
  let hf := Submodule.isLocalDiffeomorphAt_lieExpMulLieExp_zero_of_isCompl
    (I := 𝓡 d) (G := G) q p hpq.symm
  have h1_src : (1 : G) ∈ hf.localInverse.source := by
    simpa only [Submodule.lieExpMulLieExp_zero] using hf.localInverse_mem_source
  have h0_tgt : (0 : q × p) ∈ hf.localInverse.target := hf.localInverse_mem_target
  have hnhds_good : {z : q × p | z ∈ hf.localInverse.target ∧
      Submodule.lieExpMulLieExp q p z ∈ hf.localInverse.source ∧
      hf.localInverse (Submodule.lieExpMulLieExp q p z) = z} ∈ 𝓝 (0 : q × p) := by
    have h1_nhds : hf.localInverse.source ∈ 𝓝 (Submodule.lieExpMulLieExp q p 0) := by
      rw [Submodule.lieExpMulLieExp_zero]; exact hf.localInverse_open_source.mem_nhds h1_src
    filter_upwards [hf.localInverse.open_target.mem_nhds h0_tgt,
      (Submodule.contMDiff_lieExpMulLieExp q p).continuous.continuousAt.preimage_mem_nhds h1_nhds,
      hf.localInverse_eventuallyEq_left] with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hnhds_good
  let r : ℝ := min r₀ ε
  have hr_pos : 0 < r := lt_min hr₀_pos hε
  have hball_good : ∀ z : q × p, z ∈ Metric.ball (0 : q) r ×ˢ Metric.ball (0 : p) r →
      z ∈ hf.localInverse.target ∧ Submodule.lieExpMulLieExp q p z ∈ hf.localInverse.source ∧
      hf.localInverse (Submodule.lieExpMulLieExp q p z) = z := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩; apply hr₀_sub; rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_left _ _))
      (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_left _ _))
  have hinv_one : (hf.localInverse (1 : G) : q × p) = 0 := by
    simpa only [Submodule.lieExpMulLieExp_zero] using hf.localInverse_left_inv h0_tgt
  let Bprod : Set (q × p) := Metric.ball (0 : q) r ×ˢ Metric.ball (0 : p) r
  let WG : Set G := hf.localInverse.source ∩ hf.localInverse ⁻¹' Bprod
  have hWG_open : IsOpen WG :=
    hf.localInverse.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      hf.localInverse_open_source (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hWG_mem_H : ∀ x ∈ WG, x ∈ H →
      ∃ v ∈ Metric.ball (0 : p) r, lieExp (I := 𝓡 d) (v : 𝔤) = x := by
    intro x ⟨hx_src, hx_pre⟩ hxH
    let z : q × p := hf.localInverse x
    have hz_eq : lieExp (I := 𝓡 d) (z.1 : 𝔤) * lieExp (I := 𝓡 d) (z.2 : 𝔤) = x := by
      simpa only [z, Submodule.lieExpMulLieExp_apply] using hf.localInverse_right_inv hx_src
    have hz2_H : lieExp (I := 𝓡 d) (z.2 : 𝔤) ∈ H :=
      TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hH
        ((LieSubalgebra.mem_toSubmodule _).mp z.2.property)
    have hz1_H : lieExp (I := 𝓡 d) (z.1 : 𝔤) ∈ H := by
      rw [eq_mul_inv_of_mul_eq hz_eq]; exact H.mul_mem hxH (H.inv_mem hz2_H)
    have hz1_norm : ‖(z.1 : 𝔤)‖ < ε := by
      have hu : z.1 ∈ Metric.ball (0 : q) r := hx_pre.1
      rw [Metric.mem_ball, dist_zero_right] at hu; rw [Submodule.norm_coe]
      exact lt_of_lt_of_le hu (min_le_right _ _)
    exact ⟨z.2, hx_pre.2, by simpa [(hsep z.1.val z.1.property hz1_norm).mp hz1_H] using hz_eq⟩
  let diffMap : q × q → G := fun w ↦ (lieExp (I := 𝓡 d) (w.1 : 𝔤))⁻¹ * lieExp (I := 𝓡 d) (w.2 : 𝔤)
  have hdiff_cont : Continuous diffMap :=
    ((contMDiff_lieExp.continuous.comp (continuous_subtypeVal.comp continuous_fst)).inv).mul
      (contMDiff_lieExp.continuous.comp (continuous_subtypeVal.comp continuous_snd))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp (hWG_open.preimage hdiff_cont) 0
    ⟨by simpa [diffMap] using h1_src, by simp [diffMap, Bprod, hinv_one, hr_pos]⟩
  let δ : ℝ := min r δ₀
  have hδ_pos : 0 < δ := lt_min hr_pos hδ₀_pos
  let U₀ : TopologicalSpace.Opens q := ⟨Metric.ball (0 : q) δ, Metric.isOpen_ball⟩
  let σ : U₀ → G := fun u ↦ lieExp (I := 𝓡 d) ((u.val : q) : 𝔤)
  have hσ_cont : Continuous σ :=
    contMDiff_lieExp.continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  let π : G →* G ⧸ H := QuotientGroup.mk' H
  let ψ : U₀ → G ⧸ H := fun u ↦ π (σ u)
  have hψ_open : IsOpenMap ψ := by
    intro V hV
    let S : Set (q × p) := ((Subtype.val : U₀ → q) '' V) ×ˢ Metric.ball (0 : p) r
    have hS_sub : S ⊆ Bprod := by
      rintro ⟨u, v⟩ ⟨⟨u₀, _, rfl⟩, hv⟩
      exact ⟨Metric.ball_subset_ball (min_le_left _ _) u₀.property, hv⟩
    let SG : Set G := hf.localInverse.source ∩ hf.localInverse ⁻¹' S
    have hSG_open : IsOpen SG :=
      hf.localInverse.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
        hf.localInverse_open_source
        ((U₀.isOpen.isOpenMap_subtypeVal V hV).prod Metric.isOpen_ball)
    have himg : ψ '' V = QuotientGroup.mk '' SG := by
      ext qx; constructor
      · rintro ⟨u, huV, rfl⟩
        have hz_S : (u.val, (0 : p)) ∈ S := ⟨⟨u, huV, rfl⟩, Metric.mem_ball_self hr_pos⟩
        obtain ⟨_, hz_src, hz_left⟩ := hball_good _ (hS_sub hz_S)
        have hσ_eq : Submodule.lieExpMulLieExp q p (u.val, (0 : p)) = σ u := by
          simp [σ, Submodule.lieExpMulLieExp_apply]
        rw [hσ_eq] at hz_src hz_left
        exact ⟨σ u, ⟨hz_src, by simpa [hz_left] using hz_S⟩, rfl⟩
      · rintro ⟨x, ⟨hx_src, ⟨⟨u, huV, hu_eq⟩, _⟩⟩, rfl⟩
        let z := hf.localInverse x
        have hz_eq : lieExp (I := 𝓡 d) (z.1 : 𝔤) * lieExp (I := 𝓡 d) (z.2 : 𝔤) = x := by
          simpa only [z, Submodule.lieExpMulLieExp_apply] using hf.localInverse_right_inv hx_src
        have hmk2 : (QuotientGroup.mk (lieExp (I := 𝓡 d) (z.2 : 𝔤)) : G ⧸ H) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr <|
            TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hH
              ((LieSubalgebra.mem_toSubmodule _).mp z.2.property)
        refine ⟨u, huV, ?_⟩
        change π (σ u) = QuotientGroup.mk x
        rw [← hz_eq]; simp [π, σ, z, hu_eq, QuotientGroup.mk_mul, hmk2]
    rw [himg]; exact QuotientGroup.isOpenMap_coe _ hSG_open
  have hψ_inj : Function.Injective ψ := by
    intro u₁ u₂ h
    have hWG : (σ u₁)⁻¹ * σ u₂ ∈ WG := by
      change diffMap (u₁.val, u₂.val) ∈ WG; apply hδ₀_sub; rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp u₁.property) (min_le_right _ _))
        (lt_of_lt_of_le (Metric.mem_ball.mp u₂.property) (min_le_right _ _))
    obtain ⟨v, hv_ball, hv_eq⟩ := hWG_mem_H _ hWG (QuotientGroup.eq.mp h)
    have hprod_eq : Submodule.lieExpMulLieExp q p (u₁.val, v) =
        Submodule.lieExpMulLieExp q p (u₂.val, 0) := by
      simp only [Submodule.lieExpMulLieExp_apply, ZeroMemClass.coe_zero, lieExp_zero, mul_one]
      rw [hv_eq]; exact mul_inv_cancel_left (σ u₁) (σ u₂)
    obtain ⟨_, _, hleft₁⟩ :=
      hball_good (u₁.val, v) ⟨Metric.ball_subset_ball (min_le_left _ _) u₁.property, hv_ball⟩
    obtain ⟨_, _, hleft₂⟩ := hball_good (u₂.val, 0)
      ⟨Metric.ball_subset_ball (min_le_left _ _) u₂.property, Metric.mem_ball_self hr_pos⟩
    exact Subtype.ext (congrArg Prod.fst (hleft₁.symm.trans (by rw [hprod_eq, hleft₂])))
  let pr₁ : q × p →L[ℝ] q := ContinuousLinearMap.fst ℝ q p
  let ρ : G → q := fun x ↦ pr₁ (hf.localInverse x)
  refine ⟨q, hpq, U₀, ⟨0, Metric.mem_ball_self hδ_pos⟩, hf.localInverse.source, ρ, rfl,
    .of_continuous_injective_isOpenMap (QuotientGroup.continuous_mk.comp hσ_cont) hψ_inj hψ_open,
    hf.localInverse_open_source, ?_,
    pr₁.contMDiff.comp_contMDiffOn hf.localInverse.contMDiffOn_toFun, ?_⟩
  · intro u
    obtain ⟨_, hsrc, hleft⟩ := hball_good (u.val, 0)
      ⟨Metric.ball_subset_ball (min_le_left _ _) u.property, Metric.mem_ball_self hr_pos⟩
    have hσ_eq : Submodule.lieExpMulLieExp q p (u.val, (0 : p)) = σ u := by
      simp [σ, Submodule.lieExpMulLieExp_apply]
    rw [hσ_eq] at hsrc hleft
    exact ⟨hsrc, congrArg Prod.fst hleft⟩
  · intro x hx_src
    have hright : lieExp (I := 𝓡 d) ((ρ x : q) : 𝔤) *
        lieExp (I := 𝓡 d) (((hf.localInverse x).2 : p) : 𝔤) = x := by
      simpa only [ρ, pr₁, ContinuousLinearMap.coe_fst', Submodule.lieExpMulLieExp_apply] using
        hf.localInverse_right_inv hx_src
    have hmk_z2 : π (lieExp (I := 𝓡 d) (((hf.localInverse x).2 : p) : 𝔤)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hH
        ((LieSubalgebra.mem_toSubmodule _).mp (hf.localInverse x).2.property))
    calc π (lieExp (I := 𝓡 d) ((ρ x : q) : 𝔤))
        = π (lieExp (I := 𝓡 d) ((ρ x : q) : 𝔤)) *
            π (lieExp (I := 𝓡 d) (((hf.localInverse x).2 : p) : 𝔤)) := by rw [hmk_z2, mul_one]
      _ = π x := by rw [← map_mul, hright]

private theorem normal_quotient_aux {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) :
    IsFiniteDimRealLieGroup (G ⧸ H) ∧ lieDim G = lieDim H + lieDim (G ⧸ H) := by
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2; let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hLie
  have _ : IsTopologicalGroup G := hLie.isTopologicalGroup
  have _ : IsClosed (H : Set G) := hH
  have _ : T2Space (G ⧸ H) := inferInstance
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ 𝔤 := finiteDim_lieAlg d G
  obtain ⟨q, hpq, U₀, uZero, W, ρ, huZero, hψ_emb, hW_open, hσ_W, hρ_smooth, hπ_ρ⟩ :=
    exists_quotient_slice_data (d := d) H hH
  let σ : U₀ → G := fun u ↦ lieExp (I := 𝓡 d) ((u.val : q) : 𝔤)
  have hσ_smooth : ContMDiff 𝓘(ℝ, q) (𝓡 d) ∞ σ :=
    contMDiff_lieExp.comp (q.subtypeL.contMDiff.comp contMDiff_subtypeVal)
  let π : G →* G ⧸ H := QuotientGroup.mk' H
  let φ : G → U₀ → G ⧸ H := fun g u ↦ π (g * σ u)
  have hφ_emb : ∀ g : G, IsOpenEmbedding (φ g) := fun g ↦ by
    have heq : φ g = Homeomorph.mulLeft (π g) ∘ (fun u : U₀ ↦ π (σ u)) := by
      ext u; simp [φ, map_mul]
    exact heq ▸ (Homeomorph.mulLeft (π g)).isOpenEmbedding.comp hψ_emb
  have hσ_zero : σ uZero = 1 := by simp [σ, huZero]
  have hcover : ∀ qx : G ⧸ H, ∃ g : G, ∃ u : U₀, φ g u = qx := fun qx ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective qx
    exact ⟨g, uZero, by simp [φ, hσ_zero, π]⟩
  have htrans : ∀ (g₁ g₂ : G) (u₁ u₂ : U₀), φ g₁ u₁ = φ g₂ u₂ →
      ∃ T : U₀ → U₀, ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ T u₁ ∧ φ g₂ ∘ T =ᶠ[𝓝 u₁] φ g₁ := by
    intro g₁ g₂ u₁ u₂ h
    let h₀ : G := (g₂ * σ u₂)⁻¹ * (g₁ * σ u₁)
    have hh₀ : h₀ ∈ H := QuotientGroup.eq.mp h.symm
    let E : U₀ → G := fun u ↦ g₂⁻¹ * g₁ * σ u * h₀⁻¹
    have hE_smooth : ContMDiff 𝓘(ℝ, q) (𝓡 d) ∞ E :=
      (contMDiff_const.mul hσ_smooth).mul contMDiff_const
    have hEu₁ : E u₁ = σ u₂ := by simp only [E, h₀]; group
    have hEu₁_W : E u₁ ∈ W := hEu₁ ▸ (hσ_W u₂).1
    have hL_smooth : ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ (ρ ∘ E) u₁ :=
      (hρ_smooth.contMDiffAt (hW_open.mem_nhds hEu₁_W)).comp u₁ (hE_smooth u₁)
    have hLu₁ : (ρ ∘ E) u₁ ∈ U₀ := by rw [Function.comp_apply, hEu₁, (hσ_W u₂).2]; exact u₂.property
    obtain ⟨T, hT_smooth, hT_ev⟩ := exists_opens_lift_contMDiffAt U₀ u₂ hL_smooth hLu₁
    refine ⟨T, hT_smooth, ?_⟩
    filter_upwards [(hE_smooth u₁).continuousAt.preimage_mem_nhds (hW_open.mem_nhds hEu₁_W),
      hT_ev] with u huE huT
    have hmk_h0 : π h₀⁻¹ = 1 := (QuotientGroup.eq_one_iff _).mpr (H.inv_mem hh₀)
    have hT_coe : ((T u : U₀) : q) = ρ (E u) := huT
    change π (g₂ * lieExp (I := 𝓡 d) (((T u : U₀) : q) : 𝔤)) = π (g₁ * σ u)
    rw [hT_coe, map_mul, hπ_ρ (E u) huE, ← map_mul]
    have hgE : g₂ * E u = (g₁ * σ u) * h₀⁻¹ := by simp only [E]; group
    rw [hgE, map_mul, hmk_h0, mul_one]
  let _ : ChartedSpace q (G ⧸ H) :=
    TauCeti.chartedSpaceOfIsOpenEmbedding (U := fun _ : G ↦ U₀) hφ_emb hcover
  have hmanQ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ H) :=
    TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℝ, q)) (n := ∞) hφ_emb hcover htrans
  have hφ_smooth : ∀ g : G, ContMDiff 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ (φ g) := fun g ↦
    TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding (I := 𝓘(ℝ, q)) (n := ∞) hφ_emb hcover htrans g
  have hφ_loc : ∀ g : G, IsLocalDiffeomorph 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ (φ g) := fun g ↦
    TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding
      (I := 𝓘(ℝ, q)) (n := ∞) hφ_emb hcover htrans g
  have hπ_smooth : ContMDiff (𝓡 d) 𝓘(ℝ, q) ∞ π := by
    intro g₀
    let m : G → G := fun g ↦ g₀⁻¹ * g
    have hm_smooth : ContMDiff (𝓡 d) (𝓡 d) ∞ m :=
      contMDiff_mul_left (I := 𝓡 d) (n := ∞) (a := g₀⁻¹)
    have hm0 : m g₀ = σ uZero := by rw [hσ_zero]; exact inv_mul_cancel g₀
    have hm0_W : m g₀ ∈ W := hm0 ▸ (hσ_W uZero).1
    have hK_smooth : ContMDiffAt (𝓡 d) 𝓘(ℝ, q) ∞ (ρ ∘ m) g₀ :=
      (hρ_smooth.contMDiffAt (hW_open.mem_nhds hm0_W)).comp g₀ (hm_smooth g₀)
    have hKg₀ : (ρ ∘ m) g₀ ∈ U₀ := by
        rw [Function.comp_apply, hm0, (hσ_W uZero).2]; exact uZero.property
    obtain ⟨S, hS_smooth, hS_ev⟩ := exists_opens_lift_contMDiffAt U₀ uZero hK_smooth hKg₀
    refine ((hφ_smooth g₀ (S g₀)).comp g₀ hS_smooth).congr_of_eventuallyEq ?_
    filter_upwards [(hm_smooth g₀).continuousAt.preimage_mem_nhds (hW_open.mem_nhds hm0_W),
      hS_ev] with g hmg hSg
    have hS_coe : ((S g : U₀) : q) = ρ (m g) := hSg
    change π g = π (g₀ * lieExp (I := 𝓡 d) (((S g : U₀) : q) : 𝔤))
    rw [hS_coe, map_mul, hπ_ρ (m g) hmg, ← map_mul, mul_inv_cancel_left]
  have hinvQ : ContMDiff 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ (fun qx : G ⧸ H ↦ qx⁻¹) := by
    rw [TauCeti.contMDiff_iff_chartedSpaceOfIsOpenEmbedding
      (I := 𝓘(ℝ, q)) (n := ∞) hφ_emb hcover htrans]
    intro g
    have heq : (fun qx : G ⧸ H ↦ qx⁻¹) ∘ φ g = fun u : U₀ ↦ π ((g * σ u)⁻¹) := by ext u; simp [φ]
    exact heq ▸ hπ_smooth.comp ((contMDiff_inv (𝓡 d) ∞).comp (contMDiff_const.mul hσ_smooth))
  have hmulQ : ContMDiff (𝓘(ℝ, q).prod 𝓘(ℝ, q)) 𝓘(ℝ, q) ∞
      (fun r : (G ⧸ H) × (G ⧸ H) ↦ r.1 * r.2) := by
    rintro ⟨qx₁, qx₂⟩
    obtain ⟨g₁, u₁, rfl⟩ := hcover qx₁; obtain ⟨g₂, u₂, rfl⟩ := hcover qx₂
    have h1 := hφ_loc g₁ u₁; have h2 := hφ_loc g₂ u₂
    have hcomp : ContMDiffAt (𝓘(ℝ, q).prod 𝓘(ℝ, q)) 𝓘(ℝ, q) ∞
        ((fun r : (G ⧸ H) × (G ⧸ H) ↦ r.1 * r.2) ∘ Prod.map (φ g₁) (φ g₂)) (u₁, u₂) := by
      have heq : ((fun r : (G ⧸ H) × (G ⧸ H) ↦ r.1 * r.2) ∘ Prod.map (φ g₁) (φ g₂)) =
          fun w : U₀ × U₀ ↦ π ((g₁ * σ w.1) * (g₂ * σ w.2)) := by ext ⟨w₁, w₂⟩; simp [φ, map_mul]
      rw [heq]
      exact (hπ_smooth.comp (((contMDiff_const.mul (hσ_smooth.comp contMDiff_fst)).mul
        (contMDiff_const.mul (hσ_smooth.comp contMDiff_snd))))) (u₁, u₂)
    refine (hcomp.comp_of_eq (h1.contMDiffAt_localInverse.prodMap h2.contMDiffAt_localInverse)
      (by simp [h1.localInverse_left_inv h1.localInverse_mem_target,
        h2.localInverse_left_inv h2.localInverse_mem_target])).congr_of_eventuallyEq ?_
    filter_upwards [h1.localInverse_eventuallyEq_right.comp_tendsto
        (continuous_fst.tendsto (φ g₁ u₁, φ g₂ u₂)),
      h2.localInverse_eventuallyEq_right.comp_tendsto
        (continuous_snd.tendsto (φ g₁ u₁, φ g₂ u₂))] with ⟨x, y⟩ hx hy
    simp only [Function.comp_apply, Prod.map_apply, id_eq] at hx hy ⊢
    rw [hx, hy]
  have _ : LieGroup 𝓘(ℝ, q) ∞ (G ⧸ H) :=
    { hmanQ with contMDiff_mul := hmulQ, contMDiff_inv := hinvQ }
  obtain ⟨hG_dim, hfr, hH_dim⟩ := lieDim_closed_subgroup_and_ambient hLie hH
  have hQ_dim : lieDim (G ⧸ H) = Module.finrank ℝ q := lieDim_of_lieGroup (E := q) (G := G ⧸ H)
  have hadd := Submodule.finrank_add_eq_of_isCompl hpq
  exact ⟨isFiniteDimRealLieGroup_of_lieGroup (E := q) (G := G ⧸ H), by omega⟩

/-- **Cartan's closed-normal-subgroup quotient theorem**: for any finite-dimensional smooth real
Lie group `G` and any closed normal subgroup `H ◁ G`, the quotient topological group `G ⧸ H` is a
finite-dimensional smooth real Lie group. -/
theorem IsFiniteDimRealLieGroup.quotient_normal {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) :
    IsFiniteDimRealLieGroup (G ⧸ H) :=
  (normal_quotient_aux hG H hH).1

/-- **Dimension additivity for closed normal subgroups**: for any finite-dimensional smooth real
Lie group `G` and any closed normal subgroup `H ◁ G`, `lieDim G = lieDim H + lieDim (G ⧸ H)`. -/
theorem lieDim_eq_add_quotient {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) :
    lieDim G = lieDim H + lieDim (G ⧸ H) :=
  (normal_quotient_aux hG H hH).2

/-- **Local continuous slice of a closed normal Lie quotient**: for any finite-dimensional smooth
real Lie group `G` and any closed normal subgroup `H ◁ G`, there exist an open identity
neighborhood `V ⊆ G ⧸ H` and a continuous section `s : V → G` with `s ⟨1, _⟩ = 1` and
`QuotientGroup.mk' H (s v) = v.val` for all `v : V`. -/
theorem exists_continuous_localSection_quotient {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) :
    ∃ (V : Set (G ⧸ H)) (h1 : (1 : G ⧸ H) ∈ V), IsOpen V ∧
      ∃ s : V → G, Continuous s ∧ s ⟨1, h1⟩ = 1 ∧
        ∀ v : V, QuotientGroup.mk' H (s v) = v.val := by
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2; let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hLie
  have _ : IsTopologicalGroup G := hLie.isTopologicalGroup
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ 𝔤 := finiteDim_lieAlg d G
  obtain ⟨q, _, U₀, uZero, _, _, huZero, hψ_emb, _, _, _, _⟩ :=
    exists_quotient_slice_data (d := d) H hH
  let σ : U₀ → G := fun u ↦ lieExp (I := 𝓡 d) ((u.val : q) : 𝔤)
  have hσ_cont : Continuous σ :=
    contMDiff_lieExp.continuous.comp (q.subtypeL.continuous.comp continuous_subtypeVal)
  let ψ : U₀ → G ⧸ H := fun u ↦ (σ u : G ⧸ H)
  have hψ_zero : ψ uZero = 1 := by simp [ψ, σ, huZero]
  let e : U₀ ≃ₜ Set.range ψ := hψ_emb.isEmbedding.toHomeomorph
  have h1 : (1 : G ⧸ H) ∈ Set.range ψ := ⟨uZero, hψ_zero⟩
  refine ⟨Set.range ψ, h1, hψ_emb.isOpen_range, fun v ↦ σ (e.symm v),
    hσ_cont.comp e.symm.continuous, ?_, fun v ↦ ?_⟩
  · have he : e.symm ⟨1, h1⟩ = uZero :=
      e.injective (Subtype.ext ((congrArg Subtype.val (e.apply_symm_apply ⟨1, h1⟩)).trans
        hψ_zero.symm))
    simp [he, σ, huZero]
  · exact congrArg Subtype.val (e.apply_symm_apply v)

/-- The identity connected component `Subgroup.connectedComponentOfOne G` of a finite-dimensional
real Lie group `G` is a finite-dimensional real Lie group. -/
theorem IsFiniteDimRealLieGroup.connectedComponentOfOne {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G) :
    IsFiniteDimRealLieGroup (Subgroup.connectedComponentOfOne G) :=
  hG.isClosed_subgroup Subgroup.isClosed_connectedComponentOfOne

/-- The identity connected component `Subgroup.connectedComponentOfOne G` of a finite-dimensional
real Lie group `G` has the same smooth dimension as `G`. -/
theorem lieDim_connectedComponentOfOne {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G) :
    lieDim (Subgroup.connectedComponentOfOne G) = lieDim G := by
  have hopen : IsOpen (Subgroup.connectedComponentOfOne G : Set G) := by
    rw [Subgroup.coe_connectedComponentOfOne]; exact hG.isOpen_connectedComponent 1
  exact lieDim_openSubgroup hG { Subgroup.connectedComponentOfOne G with isOpen' := hopen }

/-- Every connected finite-dimensional real Lie group of smooth dimension at most `1` is
commutative. -/
theorem isMulCommutative_of_lieDim_le_one_of_connected {G : Type*} [Group G]
    [TopologicalSpace G] (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    (hd : lieDim G ≤ 1) : IsMulCommutative G := by
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2; let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G cs).mp hLie
  have _ : IsTopologicalGroup G := hLie.isTopologicalGroup
  have hd_eq : lieDim G = d := lieDim_eq_of_hasSmoothRealLieStructure hLie
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ 𝔤 := finiteDim_lieAlg d G
  have hfr : Module.finrank ℝ 𝔤 ≤ 1 := by rw [finrank_lieAlg d G, ← hd_eq]; exact hd
  have hbracket : ∀ X Y : 𝔤, ⁅X, Y⁆ = 0 := fun X Y ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfr with h0 | h1
    · have _ : Subsingleton 𝔤 := Module.finrank_zero_iff.mp h0; exact Subsingleton.elim _ _
    · let b := Module.finBasisOfFinrankEq ℝ 𝔤 h1
      have hX : X = b.repr X 0 • b 0 := by simpa using (b.sum_repr X).symm
      have hY : Y = b.repr Y 0 • b 0 := by simpa using (b.sum_repr Y).symm
      rw [hX, hY, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hlie_le : TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (⊤ : Subgroup G) ≤
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) (Subgroup.center G) := by
    rw [TauCeti.Lie.lieSubalgebraOfSubgroup_center (I := 𝓡 d)]
    intro X _; rw [LieIdeal.mem_toLieSubalgebra, LieModule.mem_maxTrivSubmodule]
    exact fun Y ↦ hbracket Y X
  have hclosed_center : IsClosed (Subgroup.center G : Set G) := by
    have heq : (Subgroup.center G : Set G) = ⋂ g : G, {x : G | g * x = x * g} := by
      ext x; simp [Subgroup.mem_center_iff]
    exact heq ▸ isClosed_iInter fun g ↦
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have htop_le : (⊤ : Subgroup G) ≤ Subgroup.center G :=
    TauCeti.Lie.le_of_lieSubalgebraOfSubgroup_le (I := 𝓡 d)
      isClosed_univ (by simpa using isPreconnected_univ) hclosed_center hlie_le
  exact ⟨⟨fun a b ↦ Subgroup.mem_center_iff.mp (htop_le (show b ∈ (⊤ : Subgroup G) from trivial))
    a⟩⟩

/-- Every compact connected $1$-dimensional smooth real Lie group is isomorphic as a topological
group to `Circle`. -/
theorem nonempty_continuousMulEquiv_circle_of_lieDim_eq_one_of_compactSpace {G : Type*}
    [Group G] [TopologicalSpace G] (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    [CompactSpace G] (hd : lieDim G = 1) : Nonempty (G ≃ₜ* Circle) := by
  have _ : IsMulCommutative G := isMulCommutative_of_lieDim_le_one_of_connected hG (hd ▸ le_rfl)
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2
  obtain rfl : d = 1 := by rw [← lieDim_eq_of_hasSmoothRealLieStructure hLie, hd]
  let _ := cs
  have _ : LieGroup (𝓡 1) ∞ G := (hasSmoothRealLieStructure_iff 1 G cs).mp hLie
  have _ : IsTopologicalGroup G := hLie.isTopologicalGroup
  obtain ⟨e⟩ := TauCeti.nonempty_continuousMulEquiv_pi_circle
    (E := EuclideanSpace ℝ (Fin 1)) (I := 𝓡 1) (G := G)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨0, by omega⟩
  exact ⟨e.trans
    { toFun := fun f ↦ f i₀, invFun := fun z _ ↦ z
      left_inv := fun f ↦ by ext j; obtain rfl : j = i₀ := Fin.ext (by omega); rfl
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_apply i₀
      continuous_invFun := continuous_pi fun _ ↦ continuous_id }⟩

/-- Every noncompact connected $1$-dimensional smooth real Lie group is isomorphic as a
topological group to `Multiplicative ℝ`. -/
theorem nonempty_continuousMulEquiv_real_of_lieDim_eq_one_of_not_compactSpace {G : Type*}
    [Group G] [TopologicalSpace G] (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    (hnc : ¬ CompactSpace G) (hd : lieDim G = 1) : Nonempty (G ≃ₜ* Multiplicative ℝ) := by
  have _ : IsMulCommutative G := isMulCommutative_of_lieDim_le_one_of_connected hG (hd ▸ le_rfl)
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2
  obtain rfl : d = 1 := by rw [← lieDim_eq_of_hasSmoothRealLieStructure hLie, hd]
  let _ := cs
  have _ : LieGroup (𝓡 1) ∞ G := (hasSmoothRealLieStructure_iff 1 G cs).mp hLie
  have _ : IsTopologicalGroup G := hLie.isTopologicalGroup
  let 𝔤 := LeftInvariantDerivation (𝓡 1) G
  let _ : FiniteDimensional ℝ 𝔤 := finiteDim_lieAlg 1 G
  have hfr : Module.finrank ℝ 𝔤 = 1 := finrank_lieAlg 1 G
  let K : AddSubgroup 𝔤 := (TauCeti.lieExpAddMonoidHom (I := 𝓡 1) (G := G)).ker
  let eqQ : (𝔤 ⧸ K) ≃ₜ+ Additive G :=
    TauCeti.lieExpQuotientKerContinuousAddEquiv (I := 𝓡 1) (G := G)
  have hK_bot : K = ⊥ := by
    by_contra hK_ne
    obtain ⟨x₀, hx₀K, hx₀_ne⟩ : ∃ x₀ ∈ K, x₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hK_ne (by ext x; exact ⟨hall x, fun hx ↦ hx.symm ▸ K.zero_mem⟩)
    have hspan_top : Submodule.span ℝ (K.toIntSubmodule : Set 𝔤) = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le _) <|
        hfr.le.trans <| (finrank_span_singleton (K := ℝ) hx₀_ne).symm.le.trans <|
          Submodule.finrank_mono (Submodule.span_mono (R := ℝ)
            (singleton_subset_iff.mpr (show x₀ ∈ (K.toIntSubmodule : Set 𝔤) from hx₀K)))
    have _ : IsZLattice ℝ K.toIntSubmodule := ⟨hspan_top⟩
    have _ : CompactSpace (𝔤 ⧸ K) := inferInstance
    have _ : CompactSpace (Additive G) := eqQ.toHomeomorph.compactSpace
    exact hnc (Additive.toMul.surjective.compactSpace continuous_toMul)
  let eqK : (𝔤 ⧸ K) ≃ₜ+ 𝔤 := hK_bot ▸
    { QuotientAddGroup.quotientBot with
      continuous_toFun := continuous_coinduced_dom.mpr continuous_id
      continuous_invFun := QuotientAddGroup.continuous_mk }
  let cle1 : 𝔤 ≃L[ℝ] ℝ :=
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := 𝓡 1) (G := G)).toContinuousLinearEquiv.trans
      ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))
  let addEq : Additive G ≃ₜ+ ℝ := eqQ.symm.trans (eqK.trans cle1.toContinuousAddEquiv)
  exact ⟨{ toFun := fun g ↦ Multiplicative.ofAdd (addEq (Additive.ofMul g))
           invFun := fun t ↦ Additive.toMul (addEq.symm (Multiplicative.toAdd t))
           left_inv := fun g ↦ by simp, right_inv := fun t ↦ by simp
           map_mul' := fun x y ↦ by rw [ofMul_mul, map_add, ofAdd_add]
           continuous_toFun := continuous_ofAdd.comp (addEq.continuous.comp continuous_ofMul)
           continuous_invFun :=
             continuous_toMul.comp (addEq.symm.continuous.comp continuous_toAdd) }⟩

/-- **Classification of $1$-dimensional connected real Lie groups**: every connected
finite-dimensional smooth real Lie group of smooth dimension `1` is isomorphic as a topological
group to either `Multiplicative ℝ` or `Circle`. -/
theorem nonempty_continuousMulEquiv_real_or_circle_of_lieDim_eq_one {G : Type*} [Group G]
    [TopologicalSpace G] (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    (hd : lieDim G = 1) :
    Nonempty (G ≃ₜ* Multiplicative ℝ) ∨ Nonempty (G ≃ₜ* Circle) := by
  by_cases hcomp : CompactSpace G
  · exact Or.inr (nonempty_continuousMulEquiv_circle_of_lieDim_eq_one_of_compactSpace hG hd)
  · exact Or.inl
      (nonempty_continuousMulEquiv_real_of_lieDim_eq_one_of_not_compactSpace hG hcomp hd)

end TopologicalGroup
