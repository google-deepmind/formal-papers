/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.ProjectiveLimit
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.Geometry.Lie.Subgroup.Atlas
import TauCeti.Geometry.Lie.Subgroup.LieGroup
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Topology.Covering.Quotient

/-!
# Lie-Quotient Kernels, Compact Peter–Weyl Approximation, and Kakutani–Kodaira Reduction

This module establishes the structural reductions for the Gleason–Yamabe theorem:

1. **Bridges to `TopologicalGroup.IsFiniteDimRealLieGroup`**: transporting any finite-dimensional
   smooth real Lie group structure (with arbitrary finite-dimensional normed model space `E`) to
   `EuclideanSpace ℝ (Fin d)`, together with closure under closed subgroups (Cartan's theorem),
   finite products, units of finite-dimensional real normed algebras, open-subgroup extensions,
   local homeomorphic homomorphisms, and quotients by discrete normal subgroups.
2. **Intersection stability of `Subgroup.IsLieQuotientKernel`**: for any topological group `G`, the
   intersection `N₁ ⊓ N₂` of two Lie quotient kernels is again a Lie quotient kernel (via the closed
   embedding `G / (N₁ ⊓ N₂) ↪ (G / N₁) × (G / N₂)`). Consequently, `AdmitsLieApproximation G`
   reduces to finding a single Lie quotient kernel inside each identity neighborhood.
3. **Compact case (Peter–Weyl + Cartan)**: every compact Hausdorff topological group satisfies
   `AdmitsLieApproximation G`, and every compact Hausdorff NSS group is a Lie group.
4. **Kakutani–Kodaira reduction**: every almost-connected locally compact Hausdorff group is
   σ-compact, and every identity neighborhood contains a compact normal subgroup `K` whose quotient
   `G / K` is first-countable, metrizable, second-countable, almost-connected, and locally compact
   Hausdorff.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise Topology

universe u

namespace TopologicalGroup

section LieGroupBridges

/-- Transport a `ChartedSpace E G` along a continuous linear equivalence `e : E ≃L[ℝ] F` to obtain
a `ChartedSpace F G`. -/
@[instance_reducible]
noncomputable def chartedSpaceOfCLE {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    (cs : ChartedSpace E G) (e : E ≃L[ℝ] F) : ChartedSpace F G where
  atlas := (· ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph) '' cs.atlas
  chartAt x := cs.chartAt x ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by
    simp [cs.mem_chart_source x]
  chart_mem_atlas x := ⟨cs.chartAt x, cs.chart_mem_atlas x, rfl⟩

/-- Any Hausdorff smooth real Lie group modeled on a finite-dimensional real normed space `E`
satisfies `IsFiniteDimRealLieGroup G`. -/
theorem isFiniteDimRealLieGroup_of_lieGroup {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [cs : ChartedSpace E G] [hLie : LieGroup 𝓘(ℝ, E) ∞ G] :
    IsFiniteDimRealLieGroup G := by
  obtain ⟨atlas, hLie'⟩ :=
    TauCeti.exists_chartedSpace_euclideanSpace_lieGroup (𝕜 := ℝ) (n := ∞) (E := E) G
  exact ⟨inferInstance, Module.finrank ℝ E, atlas, hLie'⟩

/-- **Cartan's closed subgroup theorem for `IsFiniteDimRealLieGroup`**: every closed subgroup of a
finite-dimensional smooth real Lie group is itself a finite-dimensional smooth real Lie group. -/
theorem IsFiniteDimRealLieGroup.isClosed_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    IsFiniteDimRealLieGroup K := by
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  let _ := hT2
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := hLie
  have _ : T2Space K := inferInstance
  obtain ⟨_, Φ, _, h1, hslice, hΦ, hΦsymm⟩ :=
    TauCeti.Lie.exists_isSliceChart_of_isClosed_subgroup (I := 𝓡 d) hK
  let E' := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) K).toSubmodule
  have _ : FiniteDimensional ℝ E' := inferInstance
  let _ : ContinuousMul G := continuousMul_of_contMDiffMul (𝓡 d) ∞
  let _ : ChartedSpace E' K := Subgroup.chartedSpaceOfIsSliceChart K Φ hslice h1
  have _ : IsManifold 𝓘(ℝ, E') ∞ K :=
    Subgroup.isManifold_chartedSpaceOfIsSliceChart K Φ hslice h1 hΦ hΦsymm
  have _ : LieGroup 𝓘(ℝ, E') ∞ K :=
    Subgroup.lieGroup_chartedSpaceOfIsSliceChart K Φ hslice h1 hΦ hΦsymm
  exact isFiniteDimRealLieGroup_of_lieGroup (E := E')

/-- The product of two finite-dimensional smooth real Lie groups is a finite-dimensional smooth
real Lie group. -/
theorem IsFiniteDimRealLieGroup.prod {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H]
    (hG : IsFiniteDimRealLieGroup G) (hH : IsFiniteDimRealLieGroup H) :
    IsFiniteDimRealLieGroup (G × H) := by
  obtain ⟨hT2G, d₁, cs₁, hLie₁⟩ := hG
  obtain ⟨hT2H, d₂, cs₂, hLie₂⟩ := hH
  let _ := hT2G
  let _ := hT2H
  let _ := cs₁
  let _ := cs₂
  have _ : LieGroup (𝓡 d₁) ∞ G := hLie₁
  have _ : LieGroup (𝓡 d₂) ∞ H := hLie₂
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) (G × H) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin d₁)) G (EuclideanSpace ℝ (Fin d₂)) H
  have _ : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ∞ (G × H) := by
    have h : LieGroup ((𝓡 d₁).prod (𝓡 d₂)) ∞ (G × H) := inferInstance
    rw [← modelWithCornersSelf_prod] at h
    exact h
  exact isFiniteDimRealLieGroup_of_lieGroup
    (E := EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂))

/-- The group of units `Rˣ` of a finite-dimensional real normed algebra `R` is a finite-dimensional
smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_units (R : Type*) [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] :
    IsFiniteDimRealLieGroup Rˣ := by
  have _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  exact isFiniteDimRealLieGroup_of_lieGroup (E := R)

/-- A Hausdorff topological group admitting a local homeomorphic homomorphism into a
finite-dimensional smooth real Lie group is itself a finite-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_of_isLocalHomeomorph {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [Group H] [TopologicalSpace H]
    (hH : IsFiniteDimRealLieGroup H) (f : G →* H) (hf : IsLocalHomeomorph f) :
    IsFiniteDimRealLieGroup G := by
  obtain ⟨_, d, cs, hLie⟩ := hH
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ H := hLie
  exact ⟨inferInstance, d, hf.chartedSpaceComap,
    hf.lieGroup_chartedSpaceComap (I := 𝓡 d) (n := ∞) (map_mul f)⟩

/-- A Hausdorff topological group containing an open subgroup that is a finite-dimensional smooth
real Lie group is itself a finite-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_of_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (U : OpenSubgroup G)
    (hU : IsFiniteDimRealLieGroup U) :
    IsFiniteDimRealLieGroup G := by
  obtain ⟨_, d, csU, hLieU⟩ := hU
  let _ := csU
  have _ : LieGroup (𝓡 d) ∞ U := hLieU
  let φ : G → U → G := fun g u ↦ g * (u : G)
  have hφ : ∀ g : G, IsOpenEmbedding (φ g) := fun g ↦
    (Homeomorph.mulLeft g).isOpenEmbedding.comp U.isOpen.isOpenEmbedding_subtypeVal
  have hcover : ∀ x : G, ∃ g : G, ∃ u : U, φ g u = x := fun x ↦ ⟨x, 1, by simp [φ]⟩
  let csG : ChartedSpace (EuclideanSpace ℝ (Fin d)) G :=
    TauCeti.chartedSpaceOfIsOpenEmbedding (U := fun _ : G ↦ U) hφ hcover
  have htrans : ∀ (g₁ g₂ : G) (u₁ u₂ : U), φ g₁ u₁ = φ g₂ u₂ →
      ∃ T : U → U, ContMDiffAt (𝓡 d) (𝓡 d) ∞ T u₁ ∧ φ g₂ ∘ T =ᶠ[𝓝 u₁] φ g₁ := by
    intro g₁ g₂ u₁ u₂ h
    have hmem : g₂⁻¹ * g₁ ∈ U := by
      have h1 : g₂⁻¹ * (g₁ * (u₁ : G)) = (u₂ : G) := by
        change g₂⁻¹ * φ g₁ u₁ = (u₂ : G)
        rw [h]
        simp [φ]
      have heq : g₂⁻¹ * g₁ = (u₂ : G) * (u₁ : G)⁻¹ := by
        rw [← mul_assoc] at h1
        exact eq_mul_inv_of_mul_eq h1
      rw [heq]
      exact U.mul_mem u₂.property (U.inv_mem u₁.property)
    let w : U := ⟨g₂⁻¹ * g₁, hmem⟩
    refine ⟨fun u ↦ w * u, (contMDiff_mul_left (I := 𝓡 d) (n := ∞) (a := w)).contMDiffAt,
      Eventually.of_forall fun u ↦ ?_⟩
    simp [φ, w, mul_assoc]
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G := csG
  have hmanG : IsManifold (𝓡 d) ∞ G :=
    TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (I := 𝓡 d) (n := ∞) hφ hcover htrans
  have hloc : ∀ g : G, IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ (φ g) := fun g ↦
    TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (I := 𝓡 d) (n := ∞) hφ hcover htrans g
  have hconj_at : ∀ g : G, ∃ W : Set U, W ∈ 𝓝 (1 : U) ∧
      ∃ c : U → U, ContMDiffAt (𝓡 d) (𝓡 d) ∞ c 1 ∧
        ∀ u ∈ W, g⁻¹ * (u : G) * g = (c u : G) := by
    classical
    intro g
    let Wset : Set U := {u : U | g⁻¹ * (u : G) * g ∈ U}
    have hW_open : IsOpen Wset :=
      U.isOpen.preimage ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
    let V : OpenSubgroup U :=
      { carrier := Wset
        isOpen' := hW_open
        one_mem' := by simp [Wset]
        mul_mem' := fun {a b} ha hb ↦ by
          change g⁻¹ * ((a : G) * (b : G)) * g ∈ U
          have heq : g⁻¹ * ((a : G) * (b : G)) * g =
              (g⁻¹ * (a : G) * g) * (g⁻¹ * (b : G) * g) := by group
          rw [heq]
          exact U.mul_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          change g⁻¹ * (a : G)⁻¹ * g ∈ U
          have heq : g⁻¹ * (a : G)⁻¹ * g = (g⁻¹ * (a : G) * g)⁻¹ := by group
          rw [heq]
          exact U.inv_mem ha }
    let csV := openSubgroupChartedSpace csU V
    have hLieV : HasSmoothRealLieStructure d V csV :=
      HasSmoothRealLieStructure.openSubgroup hLieU V
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) V := csV
    have _ : LieGroup (𝓡 d) ∞ V := hLieV
    let cHom : V →* U :=
      { toFun := fun v ↦ ⟨g⁻¹ * ((v : U) : G) * g, v.property⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by
          change g⁻¹ * ((a : G) * (b : G)) * g = (g⁻¹ * (a : G) * g) * (g⁻¹ * (b : G) * g)
          group) }
    have hc_cont : Continuous cHom := by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.mul (continuous_subtypeVal.comp continuous_subtypeVal)).mul
        continuous_const)
    have hc_smooth : ContMDiff (𝓡 d) (𝓡 d) ∞ cHom :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := 𝓡 d) (I' := 𝓡 d) cHom hc_cont
    let ψ := (openSubgroupToOpensHomeomorph V).pullbackDiffeomorph (𝓡 d) ∞
    let c : U → U := fun u ↦ if hu : u ∈ V then cHom ⟨u, hu⟩ else 1
    have hc_at : ContMDiffAt (𝓡 d) (𝓡 d) ∞ c 1 := by
      have hcomp_opens : ContMDiff (𝓡 d) (𝓡 d) ∞ (cHom ∘ ψ.symm) :=
        hc_smooth.comp ψ.symm.contMDiff
      have h1_mem : (1 : U) ∈ (V : TopologicalSpace.Opens U) := V.one_mem
      have hsub_at : ContMDiffAt (𝓡 d) (𝓡 d) ∞
          (fun x : (V : TopologicalSpace.Opens U) ↦ c x.val) ⟨1, h1_mem⟩ := by
        refine (hcomp_opens ⟨1, h1_mem⟩).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
        change c x.val = cHom (ψ.symm x)
        have hx : x.val ∈ V := x.property
        simp only [c, hx, ↓reduceDIte]
        rw [Homeomorph.coe_pullbackDiffeomorph_symm]
        rfl
      exact (contMDiffAt_subtype_iff (U := (V : TopologicalSpace.Opens U))
        (x := ⟨1, h1_mem⟩)).mp hsub_at
    refine ⟨(V : Set U), V.isOpen.mem_nhds V.one_mem, c, hc_at, fun u hu ↦ ?_⟩
    have hu' : u ∈ V := hu
    change g⁻¹ * (u : G) * g = ((if h : u ∈ V then cHom ⟨u, h⟩ else 1 : U) : G)
    simp only [hu', ↓reduceDIte]
    rfl
  have hmul : ContMDiff ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞ (fun p : G × G ↦ p.1 * p.2) := by
    rintro ⟨g₁, g₂⟩
    obtain ⟨W, hW_nhds, c, hc_at, hc_eq⟩ := hconj_at g₂
    have h1 := hloc g₁ 1
    have h2 := hloc g₂ 1
    have hcomp_smooth : ContMDiffAt ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
        ((fun p : G × G ↦ p.1 * p.2) ∘ Prod.map (φ g₁) (φ g₂)) (1, 1) := by
      have htarget : ContMDiffAt ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
          (φ (g₁ * g₂) ∘ fun p : U × U ↦ c p.1 * p.2) (1, 1) := by
        have hmulU : ContMDiffAt ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
            (fun p : U × U ↦ c p.1 * p.2) (1, 1) :=
          ((contMDiff_mul (𝓡 d) ∞) (c 1, 1)).comp (1, 1)
            ((hc_at.comp (1, 1) contMDiffAt_fst).prodMk contMDiffAt_snd)
        exact ((hloc (g₁ * g₂)).contMDiff (c 1 * 1)).comp (1, 1) hmulU
      refine htarget.congr_of_eventuallyEq ?_
      have hmem : (W ×ˢ Set.univ : Set (U × U)) ∈ 𝓝 ((1 : U), (1 : U)) :=
        prod_mem_nhds hW_nhds Filter.univ_mem
      filter_upwards [hmem] with ⟨u₁, u₂⟩ ⟨hu₁, _⟩
      simp only [Function.comp_apply, Prod.map_apply, φ]
      have hcu := hc_eq u₁ hu₁
      calc (g₁ * (u₁ : G)) * (g₂ * (u₂ : G))
          = (g₁ * g₂) * ((g₂⁻¹ * (u₁ : G) * g₂) * (u₂ : G)) := by group
        _ = (g₁ * g₂) * ((c u₁ : G) * (u₂ : G)) := by rw [hcu]
    have hval1 : φ g₁ 1 = g₁ := by simp [φ]
    have hval2 : φ g₂ 1 = g₂ := by simp [φ]
    have hcomp_inv : ContMDiffAt ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
        (((fun p : G × G ↦ p.1 * p.2) ∘ Prod.map (φ g₁) (φ g₂)) ∘
          Prod.map h1.localInverse h2.localInverse) (φ g₁ 1, φ g₂ 1) :=
      hcomp_smooth.comp_of_eq
        (h1.contMDiffAt_localInverse.prodMap h2.contMDiffAt_localInverse)
        (by simp [h1.localInverse_left_inv h1.localInverse_mem_target,
          h2.localInverse_left_inv h2.localInverse_mem_target])
    have hmul_at : ContMDiffAt ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
        (fun p : G × G ↦ p.1 * p.2) (φ g₁ 1, φ g₂ 1) := by
      refine hcomp_inv.congr_of_eventuallyEq ?_
      filter_upwards [h1.localInverse_eventuallyEq_right.comp_tendsto
          (continuous_fst.tendsto (φ g₁ 1, φ g₂ 1)),
        h2.localInverse_eventuallyEq_right.comp_tendsto
          (continuous_snd.tendsto (φ g₁ 1, φ g₂ 1))] with ⟨x, y⟩ hx hy
      simp only [Function.comp_apply, Prod.map_apply, id_eq] at hx hy ⊢
      rw [hx, hy]
    rwa [hval1, hval2] at hmul_at
  have hinv : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun g : G ↦ g⁻¹) := by
    intro g
    obtain ⟨W, hW_nhds, c, hc_at, hc_eq⟩ := hconj_at g⁻¹
    have hcomp_smooth : ContMDiffAt (𝓡 d) (𝓡 d) ∞
        ((fun x : G ↦ x⁻¹) ∘ φ g) 1 := by
      have htarget : ContMDiffAt (𝓡 d) (𝓡 d) ∞ (φ g⁻¹ ∘ fun u : U ↦ c u⁻¹) 1 := by
        have hcinv : ContMDiffAt (𝓡 d) (𝓡 d) ∞ (fun u : U ↦ c u⁻¹) 1 :=
          (by simpa using hc_at : ContMDiffAt (𝓡 d) (𝓡 d) ∞ c (1 : U)⁻¹).comp 1
            ((contMDiff_inv (𝓡 d) ∞) 1)
        exact ((hloc g⁻¹).contMDiff (c (1 : U)⁻¹)).comp 1 hcinv
      refine htarget.congr_of_eventuallyEq ?_
      have hmem : (Inv.inv ⁻¹' W : Set U) ∈ 𝓝 (1 : U) :=
        continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hW_nhds)
      filter_upwards [hmem] with u hu
      simp only [Function.comp_apply, φ]
      have hcu := hc_eq u⁻¹ hu
      simp only [inv_inv] at hcu
      calc (g * (u : G))⁻¹ = g⁻¹ * (g * ((u⁻¹ : U) : G) * g⁻¹) := by
            simp; group
        _ = g⁻¹ * (c u⁻¹ : G) := by rw [hcu]
    have hval : φ g 1 = g := by simp [φ]
    exact hval ▸ ((hloc g 1).contMDiffAt_comp_iff (g := fun x : G ↦ x⁻¹) le_rfl).mp hcomp_smooth
  exact ⟨inferInstance, d, csG, { hmanG with contMDiff_mul := hmul, contMDiff_inv := hinv }⟩

/-- The quotient of a finite-dimensional smooth real Lie group by a discrete normal subgroup is a
finite-dimensional smooth real Lie group. -/
theorem IsFiniteDimRealLieGroup.quotient_discrete {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) (N : Subgroup G) [N.Normal] [DiscreteTopology N] :
    IsFiniteDimRealLieGroup (G ⧸ N) := by
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  let _ := hT2
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := hLie
  have _ : IsTopologicalGroup G := hLie.isTopologicalGroup
  have _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have _ : IsClosed (N : Set G) := N.isClosed_of_discreteTopology
  have hloc := N.isLocalHomeomorph_quotientMk
  let csQ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (G ⧸ N) :=
    hloc.chartedSpace QuotientGroup.mk_surjective
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (G ⧸ N) := csQ
  have _ : IsManifold (𝓡 d) ∞ (G ⧸ N) :=
    hloc.isManifold_of_rightInverse QuotientGroup.mk_surjective.hasRightInverse.choose_spec
      (MulAction.contMDiffTransitions_quotientMk (G := N.op) (M := G))
  have hdiff : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ (QuotientGroup.mk (s := N)) :=
    hloc.isLocalDiffeomorph_chartedSpaceOfRightInverse (I := 𝓡 d) (n := ∞)
      QuotientGroup.mk_surjective.hasRightInverse.choose_spec
      (MulAction.contMDiffTransitions_quotientMk (G := N.op) (M := G))
  exact ⟨inferInstance, d, csQ,
    hdiff.lieGroup (QuotientGroup.mk' N) QuotientGroup.mk_surjective⟩

end LieGroupBridges

section IntersectionStability

/-- If `N₁` and `N₂` are compact normal subgroups of a topological group `G` with `G ⧸ N₁` and
`G ⧸ N₂` Hausdorff, then the diagonal map `G ⧸ (N₁ ⊓ N₂) → (G ⧸ N₁) × (G ⧸ N₂)` is a closed
topological embedding. -/
theorem isClosedEmbedding_quotientInfProd {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N₁ N₂ : Subgroup G} [N₁.Normal] [N₂.Normal]
    (hN₁ : CompactSpace N₁) [T2Space (G ⧸ N₂)] :
    IsClosedEmbedding
      (MonoidHom.prod
        (QuotientGroup.map (N₁ ⊓ N₂) N₁ (MonoidHom.id G) inf_le_left)
        (QuotientGroup.map (N₁ ⊓ N₂) N₂ (MonoidHom.id G) inf_le_right)) := by
  let φ₁ : G ⧸ (N₁ ⊓ N₂) →* G ⧸ N₁ :=
    QuotientGroup.map (N₁ ⊓ N₂) N₁ (MonoidHom.id G) inf_le_left
  let φ₂ : G ⧸ (N₁ ⊓ N₂) →* G ⧸ N₂ :=
    QuotientGroup.map (N₁ ⊓ N₂) N₂ (MonoidHom.id G) inf_le_right
  let φ : G ⧸ (N₁ ⊓ N₂) →* (G ⧸ N₁) × (G ⧸ N₂) := φ₁.prod φ₂
  have hq : IsQuotientMap (QuotientGroup.mk : G → G ⧸ (N₁ ⊓ N₂)) :=
    (QuotientGroup.isOpenMap_coe).isQuotientMap QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective
  have hφ₁_cont : Continuous φ₁ := hq.continuous_iff.mpr QuotientGroup.continuous_mk
  have hφ₂_cont : Continuous φ₂ := hq.continuous_iff.mpr QuotientGroup.continuous_mk
  have hφ_cont : Continuous φ := hφ₁_cont.prodMk hφ₂_cont
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have h1 : (g : G ⧸ N₁) = 1 := congrArg Prod.fst hx
    have h2 : (g : G ⧸ N₂) = 1 := congrArg Prod.snd hx
    rw [QuotientGroup.eq_one_iff] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  have hφ_closed : IsClosedMap φ := by
    intro F hF
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨q₁, q₂⟩ hq'
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    let F_G : Set G := (QuotientGroup.mk : G → G ⧸ (N₁ ⊓ N₂)) ⁻¹' F
    have hFG_closed : IsClosed F_G := hF.preimage QuotientGroup.continuous_mk
    have hN₁_comp : IsCompact (N₁ : Set G) := isCompact_iff_compactSpace.mpr hN₁
    let K : Set G := (g₁ * ·) '' (N₁ : Set G)
    have hK_comp : IsCompact K := hN₁_comp.image (continuous_const_mul g₁)
    let C : Set G := K ∩ F_G
    have hC_comp : IsCompact C := hK_comp.inter_right hFG_closed
    have hC_img_comp : IsCompact ((QuotientGroup.mk : G → G ⧸ N₂) '' C) :=
      hC_comp.image QuotientGroup.continuous_mk
    have hnotmem : (g₂ : G ⧸ N₂) ∉ (QuotientGroup.mk : G → G ⧸ N₂) '' C := by
      rintro ⟨x, ⟨⟨n, hn, rfl⟩, hxF⟩, hxn⟩
      apply hq'
      refine ⟨(g₁ * n : G), hxF, Prod.ext ?_ hxn⟩
      change ((g₁ * n : G) : G ⧸ N₁) = (g₁ : G ⧸ N₁)
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).mpr hn, mul_one]
    have _ : RegularSpace (G ⧸ N₂) := inferInstance
    obtain ⟨V₂, hV₂_open, hg₂V₂, hV₂_disj⟩ :
        ∃ V₂ : Set (G ⧸ N₂), IsOpen V₂ ∧ (g₂ : G ⧸ N₂) ∈ V₂ ∧
          Disjoint (closure V₂) ((QuotientGroup.mk : G → G ⧸ N₂) '' C) := by
      have hopen : IsOpen ((QuotientGroup.mk : G → G ⧸ N₂) '' C)ᶜ :=
        hC_img_comp.isClosed.isOpen_compl
      obtain ⟨V₂, hV₂_nhds, hV₂_cl⟩ :=
        closed_nhds_basis (g₂ : G ⧸ N₂) |>.mem_iff.mp (hopen.mem_nhds hnotmem)
      obtain ⟨U₂, hU₂_sub, hU₂_open, hg₂U₂⟩ := mem_nhds_iff.mp hV₂_nhds.1
      refine ⟨U₂, hU₂_open, hg₂U₂, Set.disjoint_left.mpr fun z hzU hzC ↦ ?_⟩
      exact hV₂_cl (hV₂_nhds.2.closure_subset_iff.mpr hU₂_sub hzU) hzC
    let K₂ : Set G := (QuotientGroup.mk : G → G ⧸ N₂) ⁻¹' closure V₂
    have hK₂_closed : IsClosed K₂ := isClosed_closure.preimage QuotientGroup.continuous_mk
    have hdisj_K : K ⊆ (F_G ∩ K₂)ᶜ := by
      intro x hxK hxFK
      exact Set.disjoint_left.mp hV₂_disj hxFK.2 ⟨x, ⟨hxK, hxFK.1⟩, rfl⟩
    have hopen_compl : IsOpen (F_G ∩ K₂)ᶜ := (hFG_closed.inter hK₂_closed).isOpen_compl
    obtain ⟨U, hU_open, h1U, hUK⟩ :
        ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ U * K ⊆ (F_G ∩ K₂)ᶜ := by
      have hprod_open : IsOpen ((fun p : G × G ↦ p.1 * p.2) ⁻¹' (F_G ∩ K₂)ᶜ) :=
        hopen_compl.preimage continuous_mul
      have hmem : ({(1 : G)} ×ˢ K) ⊆ (fun p : G × G ↦ p.1 * p.2) ⁻¹' (F_G ∩ K₂)ᶜ := by
        rintro ⟨a, b⟩ ⟨rfl, hb⟩
        simpa using hdisj_K hb
      obtain ⟨U, V, hU_open, _, h1U_sub, hKV, hUV⟩ :=
        generalized_tube_lemma isCompact_singleton hK_comp hprod_open hmem
      refine ⟨U, hU_open, h1U_sub rfl, ?_⟩
      rintro _ ⟨u, hu, k, hk, rfl⟩
      exact hUV (Set.mk_mem_prod hu (hKV hk))
    let V₁ : Set (G ⧸ N₁) := (QuotientGroup.mk : G → G ⧸ N₁) '' (U * K)
    have hV₁_open : IsOpen V₁ :=
      QuotientGroup.isOpenMap_coe _ hU_open.mul_right
    have hg₁V₁ : (g₁ : G ⧸ N₁) ∈ V₁ := by
      refine ⟨g₁, ?_, rfl⟩
      exact ⟨1, h1U, g₁, ⟨1, N₁.one_mem, mul_one g₁⟩, one_mul g₁⟩
    refine Filter.mem_of_superset ((hV₁_open.prod hV₂_open).mem_nhds ⟨hg₁V₁, hg₂V₂⟩) ?_
    rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨z, hzF, hφz⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    have hxa : (x : G ⧸ N₁) = a := congrArg Prod.fst hφz
    have hxb : (x : G ⧸ N₂) = b := congrArg Prod.snd hφz
    obtain ⟨y, ⟨u, hu, k, ⟨n, hn, rfl⟩, rfl⟩, hyx⟩ := hxa ▸ ha
    have hxy : (u * (g₁ * n))⁻¹ * x ∈ N₁ := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hyx,
        inv_mul_cancel]
    have hx_UK : x ∈ U * K := by
      refine ⟨u, hu, g₁ * (n * ((u * (g₁ * n))⁻¹ * x)),
        ⟨n * ((u * (g₁ * n))⁻¹ * x), N₁.mul_mem hn hxy, rfl⟩, ?_⟩
      group
    have hx_K₂ : x ∈ K₂ := subset_closure (hxb ▸ hb)
    exact hUK hx_UK ⟨hzF, hx_K₂⟩
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hφ_cont hφ_inj hφ_closed

/-- The intersection of two `IsLieQuotientKernel` subgroups of a topological group is again an
`IsLieQuotientKernel` subgroup. -/
theorem Subgroup.IsLieQuotientKernel.inf {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N₁ N₂ : Subgroup G}
    (h₁ : N₁.IsLieQuotientKernel) (h₂ : N₂.IsLieQuotientKernel) :
    (N₁ ⊓ N₂).IsLieQuotientKernel := by
  have hN₁_comp : CompactSpace N₁ := h₁.compactSpace
  have _ : N₁.Normal := h₁.normal
  have _ : N₂.Normal := h₂.normal
  have hLie₁ : IsFiniteDimRealLieGroup (G ⧸ N₁) := h₁.isFiniteDimRealLieGroup
  have hLie₂ : IsFiniteDimRealLieGroup (G ⧸ N₂) := h₂.isFiniteDimRealLieGroup
  have _ : T2Space (G ⧸ N₁) := hLie₁.t2Space
  have _ : T2Space (G ⧸ N₂) := hLie₂.t2Space
  have hN₂_closed : IsClosed (N₂ : Set G) := by
    have h1 : IsClosed ({(1 : G ⧸ N₂)} : Set (G ⧸ N₂)) := isClosed_singleton
    have heq : (N₂ : Set G) = (QuotientGroup.mk : G → G ⧸ N₂) ⁻¹' {1} := by
      ext x
      simp [QuotientGroup.eq_one_iff]
    exact heq ▸ h1.preimage QuotientGroup.continuous_mk
  have hinf_comp : CompactSpace ↥(N₁ ⊓ N₂) :=
    isCompact_iff_compactSpace.mp
      ((isCompact_iff_compactSpace.mpr hN₁_comp).inter_right hN₂_closed)
  have hNormal : (N₁ ⊓ N₂).Normal := inferInstance
  let φ : G ⧸ (N₁ ⊓ N₂) →* (G ⧸ N₁) × (G ⧸ N₂) :=
    MonoidHom.prod
      (QuotientGroup.map (N₁ ⊓ N₂) N₁ (MonoidHom.id G) inf_le_left)
      (QuotientGroup.map (N₁ ⊓ N₂) N₂ (MonoidHom.id G) inf_le_right)
  have hEmb : IsClosedEmbedding φ := isClosedEmbedding_quotientInfProd hN₁_comp
  have hProdLie : IsFiniteDimRealLieGroup ((G ⧸ N₁) × (G ⧸ N₂)) := hLie₁.prod hLie₂
  have hRangeLie : IsFiniteDimRealLieGroup φ.range :=
    hProdLie.isClosed_subgroup (by simpa [MonoidHom.coe_range] using hEmb.isClosed_range)
  have hbij : Function.Bijective φ.rangeRestrict :=
    ⟨fun x y h ↦ hEmb.injective (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  let e : G ⧸ (N₁ ⊓ N₂) ≃ₜ* φ.range :=
    { toMulEquiv := MulEquiv.ofBijective φ.rangeRestrict hbij
      continuous_toFun := hEmb.continuous.subtype_mk _
      continuous_invFun := by
        have hopen : IsOpenMap (φ.rangeRestrict : G ⧸ (N₁ ⊓ N₂) → φ.range) := by
          intro U hU
          have hcl : IsClosed (φ '' Uᶜ) := hEmb.isClosedMap _ hU.isClosed_compl
          have heq : (φ.rangeRestrict '' U)ᶜ = (Subtype.val : φ.range → _) ⁻¹' (φ '' Uᶜ) := by
            ext ⟨y, x, rfl⟩
            constructor
            · intro h
              refine ⟨x, fun hxU ↦ h ⟨x, hxU, rfl⟩, rfl⟩
            · rintro ⟨x', hx', hxx'⟩ ⟨x'', hx'', hxx''⟩
              have h1 : x' = x := hEmb.injective hxx'
              have h2 : x'' = x := hEmb.injective (congrArg Subtype.val hxx'')
              exact hx' (h1 ▸ h2 ▸ hx'')
          rw [← isClosed_compl_iff, heq]
          exact hcl.preimage continuous_subtypeVal
        exact (Equiv.ofBijective φ.rangeRestrict hbij).continuous_symm_iff.mpr hopen }
  exact ⟨hinf_comp, hNormal, hRangeLie.of_continuousMulEquiv e⟩

/-- Reduction of `AdmitsLieApproximation G` to finding a single Lie quotient kernel inside every
identity neighborhood (using `Subgroup.IsLieQuotientKernel.inf` to direct the family in the same
universe `Type u`). -/
theorem admitsLieApproximation_of_forall_exists_isLieQuotientKernel {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (h : ∀ U ∈ 𝓝 (1 : G), ∃ N : Subgroup G, N.IsLieQuotientKernel ∧ (N : Set G) ⊆ U) :
    AdmitsLieApproximation G := by
  let J : Type u := {N : Subgroup G // N.IsLieQuotientKernel}ᵒᵈ
  have hNonempty : Nonempty J := by
    obtain ⟨N, hN, _⟩ := h Set.univ Filter.univ_mem
    exact ⟨OrderDual.toDual ⟨N, hN⟩⟩
  have hDir : IsDirected J (· ≤ ·) := by
    refine ⟨fun a b ↦ ?_⟩
    let Na := (OrderDual.ofDual a).val
    let Nb := (OrderDual.ofDual b).val
    have ha : Na.IsLieQuotientKernel := (OrderDual.ofDual a).property
    have hb : Nb.IsLieQuotientKernel := (OrderDual.ofDual b).property
    refine ⟨OrderDual.toDual ⟨Na ⊓ Nb, Subgroup.IsLieQuotientKernel.inf ha hb⟩, ?_, ?_⟩
    · exact (inf_le_left : Na ⊓ Nb ≤ Na)
    · exact (inf_le_right : Na ⊓ Nb ≤ Nb)
  let tower : J → Subgroup G := fun j ↦ (OrderDual.ofDual j).val
  have hLie : ∀ j : J, (tower j).IsLieQuotientKernel := fun j ↦ (OrderDual.ofDual j).property
  have hAnti : Antitone tower := fun _ _ hab ↦ hab
  have hInf : (⨅ j, tower j) = ⊥ := by
    refine eq_bot_iff.mpr fun g hg ↦ ?_
    by_contra hne
    have hU : ({g}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
      isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne)
    obtain ⟨N, hN, hNU⟩ := h _ hU
    have hgN : g ∈ N := Subgroup.mem_iInf.mp hg (OrderDual.toDual ⟨N, hN⟩)
    exact hNU hgN rfl
  exact ⟨J, inferInstance, hDir, hNonempty, tower,
    Subgroup.isLieApproximationTower_of_iInf_eq_bot tower hLie hAnti hInf⟩

end IntersectionStability

section CompactPeterWeyl

/-- **Peter–Weyl Lie approximation for compact Hausdorff groups**: every identity neighborhood in
a compact Hausdorff topological group contains a compact normal Lie quotient kernel. -/
theorem peterWeyl_exists_isLieQuotientKernel_subset_nhds {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ N : Subgroup G, N.IsLieQuotientKernel ∧ (N : Set G) ⊆ U := by
  obtain ⟨W, hWU, hW_open, h1W⟩ := mem_nhds_iff.mp hU
  have hcomp_W : IsCompact (Wᶜ : Set G) := hW_open.isClosed_compl.isCompact
  have hcov : ∀ g ∈ Wᶜ, ∃ (n : ℕ) (π : ContRepresentation ℝ G (EuclideanSpace ℝ (Fin n))),
      Continuous π ∧ π g ≠ 1 := by
    intro g hg
    have hne : g ≠ 1 := fun h1 ↦ hg (h1 ▸ h1W)
    obtain ⟨n, π, hπ, hneq⟩ := TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℝ) g 1 hne
    exact ⟨n, π, hπ, by simpa [map_one] using hneq⟩
  choose dim rep hrep_cont hrep_ne using hcov
  let V : ↥(Wᶜ : Set G) → Set G := fun g ↦ {x : G | rep g.val g.property x ≠ 1}
  have hV_open : ∀ g : ↥(Wᶜ : Set G), IsOpen (V g) := fun g ↦
    isClosed_singleton.isOpen_compl.preimage (hrep_cont g.val g.property)
  have hV_cover : Wᶜ ⊆ ⋃ g : ↥(Wᶜ : Set G), V g := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hrep_ne x hx⟩
  obtain ⟨s, hs⟩ := hcomp_W.elim_finite_subcover V hV_open hV_cover
  have hker_sub : ∀ g : G, (∀ i ∈ s, rep i.val i.property g = 1) → g ∈ U := by
    intro g hall
    apply hWU
    by_contra hgW
    obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.mp (hs hgW)
    exact hgi (hall i hi)
  let R := ∀ i : s, (EuclideanSpace ℝ (Fin (dim i.val.val i.val.property)) →L[ℝ]
    EuclideanSpace ℝ (Fin (dim i.val.val i.val.property)))
  let Φ : G →* Rˣ :=
    { toFun := fun g ↦
        { val := fun i ↦ rep i.val.val i.val.property g
          inv := fun i ↦ rep i.val.val i.val.property g⁻¹
          val_inv := by
            funext i
            change rep i.val.val i.val.property g * rep i.val.val i.val.property g⁻¹ = 1
            rw [← map_mul (rep i.val.val i.val.property), mul_inv_cancel, map_one
                (rep i.val.val i.val.property)]
          inv_val := by
            funext i
            change rep i.val.val i.val.property g⁻¹ * rep i.val.val i.val.property g = 1
            rw [← map_mul (rep i.val.val i.val.property), inv_mul_cancel, map_one
                (rep i.val.val i.val.property)] }
      map_one' := by
        apply Units.ext
        funext i
        exact map_one (rep i.val.val i.val.property)
      map_mul' := fun g h ↦ by
        apply Units.ext
        funext i
        exact map_mul (rep i.val.val i.val.property) g h }
  have hΦ_cont : Continuous Φ := by
    rw [Units.isOpenEmbedding_val.isEmbedding.continuous_iff]
    exact continuous_pi fun i ↦ hrep_cont i.val.val i.val.property
  have hker_U : (Φ.ker : Set G) ⊆ U := by
    intro g hg
    refine hker_sub g fun i hi ↦ ?_
    exact congrFun (congrArg Units.val hg) ⟨i, hi⟩
  have hker_closed : IsClosed (Φ.ker : Set G) :=
    isClosed_singleton.preimage hΦ_cont
  have hker_comp : CompactSpace Φ.ker :=
    isCompact_iff_compactSpace.mp hker_closed.isCompact
  have hR_lie : IsFiniteDimRealLieGroup Rˣ := isFiniteDimRealLieGroup_units R
  have hRange_closed : IsClosed (Φ.range : Set Rˣ) :=
    (isCompact_range hΦ_cont).isClosed
  have hRange_lie : IsFiniteDimRealLieGroup Φ.range :=
    hR_lie.isClosed_subgroup hRange_closed
  let qmap : G ⧸ Φ.ker →* Φ.range :=
    QuotientGroup.lift Φ.ker Φ.rangeRestrict (fun g hg ↦ Subtype.ext hg)
  have hq : IsQuotientMap (QuotientGroup.mk : G → G ⧸ Φ.ker) :=
    (QuotientGroup.isOpenMap_coe).isQuotientMap QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective
  have hqmap_cont : Continuous qmap := hq.continuous_iff.mpr (hΦ_cont.subtype_mk _)
  have hqmap_bij : Function.Bijective qmap := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro x hx
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [QuotientGroup.eq_one_iff]
      exact congrArg Subtype.val hx
    · rintro ⟨y, g, rfl⟩
      exact ⟨g, rfl⟩
  have _ : CompactSpace (G ⧸ Φ.ker) := Quotient.compactSpace
  have _ : T2Space Φ.range := inferInstance
  let e : G ⧸ Φ.ker ≃ₜ* Φ.range :=
    { toMulEquiv := MulEquiv.ofBijective qmap hqmap_bij
      continuous_toFun := hqmap_cont
      continuous_invFun := (hqmap_cont.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective qmap hqmap_bij)).continuous_invFun }
  exact ⟨Φ.ker, ⟨hker_comp, inferInstance, hRange_lie.of_continuousMulEquiv e⟩, hker_U⟩

/-- Every compact Hausdorff topological group admits projective Lie approximation. -/
theorem peterWeyl_admitsLieApproximation_of_compactSpace {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    AdmitsLieApproximation G :=
  admitsLieApproximation_of_forall_exists_isLieQuotientKernel
    (fun _ hU ↦ peterWeyl_exists_isLieQuotientKernel_subset_nhds hU)

/-- **Peter–Weyl NSS criterion**: every compact Hausdorff topological group with no small
subgroups is a finite-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_of_compactSpace_hasNoSmallSubgroups {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hNSS : HasNoSmallSubgroups G) :
    IsFiniteDimRealLieGroup G := by
  obtain ⟨U, hU, htriv⟩ := hNSS
  obtain ⟨N, hN, hNU⟩ := peterWeyl_exists_isLieQuotientKernel_subset_nhds hU
  have hbot : N = ⊥ := htriv N hNU
  subst hbot
  have hLieQ : IsFiniteDimRealLieGroup (G ⧸ (⊥ : Subgroup G)) := hN.isFiniteDimRealLieGroup
  have hbij : Function.Bijective (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) := by
    refine ⟨fun a b h ↦ ?_, QuotientGroup.mk_surjective⟩
    have h1 : a⁻¹ * b ∈ (⊥ : Subgroup G) := QuotientGroup.eq.mp h
    exact inv_mul_eq_one.mp h1
  let e : G ≃ₜ* (G ⧸ (⊥ : Subgroup G)) :=
    { toMulEquiv := MulEquiv.ofBijective (QuotientGroup.mk' (⊥ : Subgroup G)) hbij
      continuous_toFun := QuotientGroup.continuous_mk
      continuous_invFun :=
        (Equiv.ofBijective _ hbij).continuous_symm_iff.mpr QuotientGroup.isOpenMap_coe }
  exact hLieQ.of_continuousMulEquiv e

end CompactPeterWeyl

section KakutaniKodaira

private theorem isCompact_pow_set {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Set G} (hV : IsCompact V) : ∀ n : ℕ, IsCompact (V ^ n)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ]
      exact (isCompact_pow_set hV n).mul hV

private theorem inv_pow_set {G : Type*} [Group G] {V : Set G} (hVs : V⁻¹ = V) :
    ∀ n : ℕ, (V ^ n)⁻¹ = V ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ', mul_inv_rev, inv_pow_set hVs n, hVs, ← pow_succ, pow_succ']

/-- Every almost-connected locally compact Hausdorff topological group is σ-compact. -/
theorem sigmaCompactSpace_of_isAlmostConnected {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (hAC : IsAlmostConnected G) :
    SigmaCompactSpace G := by
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let V : Set G := K₀ ∩ K₀⁻¹
  have hV_comp : IsCompact V := hK₀_comp.inter hK₀_comp.inv
  have hV_nhds : V ∈ 𝓝 (1 : G) :=
    Filter.inter_mem hK₀_nhds (inv_mem_nhds_one G hK₀_nhds)
  have hV_symm : V⁻¹ = V := by
    ext x
    simp [V, and_comm]
  have h1V : (1 : G) ∈ V := mem_of_mem_nhds hV_nhds
  let H : Subgroup G :=
    { carrier := ⋃ n : ℕ, V ^ n
      mul_mem' := by
        intro a b ha hb
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨m + n, ?_⟩
        rw [pow_add]
        exact Set.mul_mem_mul hm hn
      one_mem' := Set.mem_iUnion.mpr ⟨0, by simp⟩
      inv_mem' := by
        intro a ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        rw [← inv_pow_set hV_symm n]
        exact Set.inv_mem_inv.mpr hn }
  have hV_sub_H : V ⊆ (H : Set G) := fun x hx ↦ Set.mem_iUnion.mpr ⟨1, by simpa using hx⟩
  have hH_open : IsOpen (H : Set G) :=
    Subgroup.isOpen_of_mem_nhds H (Filter.mem_of_superset hV_nhds hV_sub_H)
  have hH_clopen : IsClopen (H : Set G) := ⟨H.isClosed_of_isOpen hH_open, hH_open⟩
  have hG0_le : Subgroup.connectedComponentOfOne G ≤ H :=
    (isPreconnected_connectedComponent.subset_isClopen hH_clopen
      ⟨(1 : G), mem_connectedComponent, H.one_mem⟩)
  let π₀ : G → G ⧸ Subgroup.connectedComponentOfOne G := QuotientGroup.mk
  have hcov_open : ∀ g : G, IsOpen (π₀ '' ((g • (H : Set G)))) := fun g ↦
    QuotientGroup.isOpenMap_coe _ (hH_open.leftCoset g)
  have hcov : (Set.univ : Set (G ⧸ Subgroup.connectedComponentOfOne G)) ⊆
      ⋃ g : G, π₀ '' (g • (H : Set G)) := by
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Set.mem_iUnion.mpr ⟨g, g, ⟨1, H.one_mem, by simp⟩, rfl⟩
  have _ : CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G) :=
    (isAlmostConnected_iff G).mp hAC
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hcov_open hcov
  refine ⟨⟨fun n ↦ ⋃ g ∈ s, g • (V ^ n), fun n ↦ s.isCompact_biUnion fun g _ ↦
    (isCompact_pow_set hV_comp n).smul g, ?_⟩⟩
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨g, hgs, y, ⟨h, hh, rfl⟩, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (π₀ x)))
  have hmem : (g * h)⁻¹ * x ∈ Subgroup.connectedComponentOfOne G := QuotientGroup.eq.mp hxy
  have hgx : g⁻¹ * x ∈ H := by
    have : g⁻¹ * x = h * ((g * h)⁻¹ * x) := by group
    rw [this]
    exact H.mul_mem hh (hG0_le hmem)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hgx
  refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨g, hgs, g⁻¹ * x, hn, ?_⟩⟩
  simp

private theorem exists_compact_symm_nhd_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {C U : Set G} (hC : IsCompact C) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ W : Set G, IsCompact W ∧ W ∈ 𝓝 (1 : G) ∧ W⁻¹ = W ∧ W * W ⊆ U ∧
      ∀ c ∈ C, ∀ x ∈ W, c * x * c⁻¹ ∈ U := by
  obtain ⟨U₁, hU₁_nhds, hU₁_mul⟩ := exists_nhds_one_split hU
  have hconj_nhds : ∃ W₀ ∈ 𝓝 (1 : G), ∀ c ∈ C, ∀ x ∈ W₀, c * x * c⁻¹ ∈ U := by
    have hpt : ∀ c ∈ C, ∃ (A B : Set G), IsOpen A ∧ c ∈ A ∧ IsOpen B ∧ (1 : G) ∈ B ∧
        ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ ∈ U := by
      intro c _
      have hcont : ContinuousAt (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) (c, 1) :=
        ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).continuousAt
      have hpre : (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) ⁻¹' U ∈ 𝓝 (c, (1 : G)) :=
        hcont.preimage_mem_nhds (by simpa using hU)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      obtain ⟨A₀, hA₀, B₀, hB₀, hAB⟩ := hpre
      obtain ⟨A, hAA₀, hA_open, hcA⟩ := mem_nhds_iff.mp hA₀
      obtain ⟨B, hBB₀, hB_open, h1B⟩ := mem_nhds_iff.mp hB₀
      exact ⟨A, B, hA_open, hcA, hB_open, h1B, fun a ha b hb ↦
        hAB (Set.mk_mem_prod (hAA₀ ha) (hBB₀ hb))⟩
    choose A B hA_open hcA hB_open h1B hAB using hpt
    have hcov : C ⊆ ⋃ c : C, A c.val c.property := fun c hc ↦ Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hcA c hc⟩
    obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun c : C ↦ A c.val c.property)
      (fun c ↦ hA_open c.val c.property) hcov
    refine ⟨⋂ c ∈ s, B c.val c.property, (Filter.biInter_mem s.finite_toSet).mpr
      fun c _ ↦ (hB_open c.val c.property).mem_nhds (h1B c.val c.property), ?_⟩
    intro c hc x hx
    obtain ⟨d, hds, hcd⟩ := Set.mem_iUnion₂.mp (hs hc)
    exact hAB d.val d.property c hcd x (Set.mem_iInter₂.mp hx d hds)
  obtain ⟨W₀, hW₀_nhds, hW₀_conj⟩ := hconj_nhds
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have htarget : K ∩ U₁ ∩ W₀ ∈ 𝓝 (1 : G) :=
    Filter.inter_mem (Filter.inter_mem hK_nhds hU₁_nhds) hW₀_nhds
  obtain ⟨O, hO_sub, hO_open, h1O⟩ := mem_nhds_iff.mp htarget
  obtain ⟨K₁, hK₁_comp, hK₁_int, hK₁_sub⟩ := exists_compact_subset hO_open h1O
  have hK₁_nhds : K₁ ∈ 𝓝 (1 : G) := mem_interior_iff_mem_nhds.mp hK₁_int
  let W : Set G := K₁ ∩ K₁⁻¹
  refine ⟨W, hK₁_comp.inter hK₁_comp.inv,
    Filter.inter_mem hK₁_nhds (inv_mem_nhds_one G hK₁_nhds),
    by ext x; simp [W, and_comm], ?_, ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hU₁_mul a (hO_sub (hK₁_sub ha.1)).1.2 b (hO_sub (hK₁_sub hb.1)).1.2
  · intro c hc x hx
    exact hW₀_conj c hc x (hO_sub (hK₁_sub hx.1)).2

private theorem locallyCompactSpace_quotient_aux {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (K : Subgroup G) :
    LocallyCompactSpace (G ⧸ K) := by
  refine ⟨fun q U hU ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hpre : (QuotientGroup.mk : G → G ⧸ K) ⁻¹' U ∈ 𝓝 g :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds hU
  obtain ⟨O, hOU, hO_open, hgO⟩ := mem_nhds_iff.mp hpre
  obtain ⟨C, hC_comp, hC_int, hC_sub⟩ := exists_compact_subset hO_open hgO
  exact ⟨QuotientGroup.mk '' C,
    QuotientGroup.isOpenMap_coe.image_mem_nhds (mem_interior_iff_mem_nhds.mp hC_int),
    Set.image_subset_iff.mpr (hC_sub.trans hOU), hC_comp.image QuotientGroup.continuous_mk⟩

/-- **Kakutani–Kodaira theorem**: in any σ-compact locally compact Hausdorff topological group `G`,
every identity neighborhood `U ∈ 𝓝 1` contains a compact normal subgroup `K ◁ G` such that `G ⧸ K`
is metrizable, second-countable, locally compact, and Hausdorff. -/
theorem exists_compact_normal_metrizable_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ K : Subgroup G, CompactSpace K ∧ K.Normal ∧ (K : Set G) ⊆ U ∧
      MetrizableSpace (G ⧸ K) ∧ SecondCountableTopology (G ⧸ K) ∧
      LocallyCompactSpace (G ⧸ K) ∧ T2Space (G ⧸ K) := by
  let C : ℕ → Set G := fun n ↦ ⋃ k ∈ Finset.range (n + 1), compactCovering G k
  have hC_comp : ∀ n, IsCompact (C n) := fun n ↦
    (Finset.range (n + 1)).isCompact_biUnion fun k _ ↦ isCompact_compactCovering G k
  have hC_mono : Monotone C := fun m n hmn x hx ↦ by
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk)
      (Nat.add_le_add_right hmn 1)), hxk⟩
  have hC_univ : ∀ g : G, ∃ m, g ∈ C m := fun g ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (iUnion_compactCovering G ▸ Set.mem_univ g)
    exact ⟨m, Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hm⟩⟩
  have hstep : ∀ (n : ℕ) (S : Set G), S ∈ 𝓝 (1 : G) →
      ∃ W : Set G, IsCompact W ∧ W ∈ 𝓝 (1 : G) ∧ W⁻¹ = W ∧ W ⊆ S ∧ W * W ⊆ S ∧
        ∀ c ∈ C n, ∀ x ∈ W, c * x * c⁻¹ ∈ S := by
    intro n S hS
    obtain ⟨W, hWc, hWn, hWs, hWm, hWconj⟩ := exists_compact_symm_nhd_conj (hC_comp n) hS
    refine ⟨W, hWc, hWn, hWs, ?_, hWm, hWconj⟩
    intro x hx
    simpa using hWm (Set.mul_mem_mul hx (mem_of_mem_nhds hWn))
  have hbase_ex := exists_compact_symm_nhd_conj (C := (∅ : Set G)) isCompact_empty hU
  let P := {W : Set G // IsCompact W ∧ W ∈ 𝓝 (1 : G) ∧ W⁻¹ = W}
  let p0 : P := ⟨Classical.choose hbase_ex, (Classical.choose_spec hbase_ex).1,
    (Classical.choose_spec hbase_ex).2.1, (Classical.choose_spec hbase_ex).2.2.1⟩
  let stepFn : ℕ → P → P := fun n prev ↦
    let h := hstep n prev.val prev.property.2.1
    ⟨Classical.choose h, (Classical.choose_spec h).1,
      (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2.1⟩
  let build : ℕ → P := Nat.rec p0 stepFn
  let V : ℕ → Set G := fun n ↦ (build n).val
  have hV_comp : ∀ n, IsCompact (V n) := fun n ↦ (build n).property.1
  have hV_nhds : ∀ n, V n ∈ 𝓝 (1 : G) := fun n ↦ (build n).property.2.1
  have hV_symm : ∀ n, (V n)⁻¹ = V n := fun n ↦ (build n).property.2.2
  have hV0_sub : V 0 ⊆ U := by
    intro x hx
    have hx' : x ∈ Classical.choose hbase_ex := hx
    have hspec := Classical.choose_spec hbase_ex
    exact hspec.2.2.2.1 (by simpa using Set.mul_mem_mul hx' (mem_of_mem_nhds hspec.2.1))
  have hV_succ_sub : ∀ n, V (n + 1) ⊆ V n := fun n ↦
    (Classical.choose_spec (hstep n (build n).val (build n).property.2.1)).2.2.2.1
  have hV_succ_mul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n := fun n ↦
    (Classical.choose_spec (hstep n (build n).val (build n).property.2.1)).2.2.2.2.1
  have hV_succ_conj : ∀ n, ∀ c ∈ C n, ∀ x ∈ V (n + 1), c * x * c⁻¹ ∈ V n := fun n ↦
    (Classical.choose_spec (hstep n (build n).val (build n).property.2.1)).2.2.2.2.2
  have hV_anti : Antitone V := antitone_nat_of_succ_le hV_succ_sub
  let K : Subgroup G :=
    { carrier := ⋂ n : ℕ, V n
      mul_mem' := fun {a b} ha hb ↦ Set.mem_iInter.mpr fun n ↦
        hV_succ_mul n (Set.mul_mem_mul (Set.mem_iInter.mp ha (n + 1))
          (Set.mem_iInter.mp hb (n + 1)))
      one_mem' := Set.mem_iInter.mpr fun n ↦ mem_of_mem_nhds (hV_nhds n)
      inv_mem' := fun {a} ha ↦ Set.mem_iInter.mpr fun n ↦ by
        rw [← hV_symm n]
        exact Set.inv_mem_inv.mpr (Set.mem_iInter.mp ha n) }
  have hK_norm : K.Normal := ⟨fun x hx g ↦ Set.mem_iInter.mpr fun n ↦ by
    obtain ⟨m, hm⟩ := hC_univ g
    let k := max m n
    have hgk : g ∈ C k := hC_mono (le_max_left m n) hm
    have hxk : x ∈ V (k + 1) := Set.mem_iInter.mp hx (k + 1)
    exact hV_anti (le_max_right m n) (hV_succ_conj k g hgk x hxk)⟩
  have _ : K.Normal := hK_norm
  have hK_closed : IsClosed (K : Set G) :=
    isClosed_iInter fun n ↦ (hV_comp n).isClosed
  have _ : IsClosed (K : Set G) := hK_closed
  have hK_comp_set : IsCompact (K : Set G) :=
    (hV_comp 0).of_isClosed_subset hK_closed (Set.iInter_subset V 0)
  have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp_set
  have hK_sub : (K : Set G) ⊆ U := (Set.iInter_subset V 0).trans hV0_sub
  have _ : T2Space (G ⧸ K) := inferInstance
  have _ : LocallyCompactSpace (G ⧸ K) := locallyCompactSpace_quotient_aux K
  let π : G → G ⧸ K := QuotientGroup.mk
  have hbasis : (𝓝 (1 : G ⧸ K)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ π '' V n) := by
    refine ⟨fun W ↦ ⟨fun hW ↦ ?_, ?_⟩⟩
    · obtain ⟨O, hOW, hO_open, h1O⟩ := mem_nhds_iff.mp hW
      let F : ℕ → Set G := fun n ↦ V n \ (π ⁻¹' O)
      have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
        (hV_comp n).isClosed.sdiff (hO_open.preimage QuotientGroup.continuous_mk)
      have hF_inter : (⋂ n, F n) = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, F,
          Set.mem_sdiff, not_and, not_not]
        by_contra hall
        push Not at hall
        have hxK : x ∈ (K : Set G) := Set.mem_iInter.mpr fun n ↦ (hall n).1
        have hπx : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hxK
        exact (hall 0).2 (by simpa [hπx] using h1O)
      have hF_anti : Antitone F := fun _ _ hle ↦ Set.sdiff_subset_sdiff_left (hV_anti hle)
      have hne_exists : ∃ n, F n = ∅ := by
        by_contra hne
        push Not at hne
        have hnonempty := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          F (fun a b ↦ ⟨max a b, hF_anti (le_max_left a b), hF_anti (le_max_right a b)⟩)
          hne
          (fun n ↦ (hV_comp n).of_isClosed_subset (hF_closed n) Set.sdiff_subset)
          hF_closed
        rw [hF_inter] at hnonempty
        exact Set.not_nonempty_empty hnonempty
      obtain ⟨n, hn⟩ := hne_exists
      refine ⟨n, trivial, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hxO : x ∈ π ⁻¹' O := by
        by_contra hno
        have : x ∈ F n := ⟨hx, hno⟩
        rw [hn] at this
        exact this
      exact hOW hxO
    · rintro ⟨n, -, hnW⟩
      have hmem : π '' V n ∈ 𝓝 (1 : G ⧸ K) := by
        have h1 : π 1 = 1 := rfl
        rw [← h1]
        exact QuotientGroup.isOpenMap_coe.image_mem_nhds (hV_nhds n)
      exact Filter.mem_of_superset hmem hnW
  have hcg_nhds : (𝓝 (1 : G ⧸ K)).IsCountablyGenerated :=
    (Filter.HasCountableBasis.mk hbasis Set.countable_univ).isCountablyGenerated
  let _ : UniformSpace (G ⧸ K) := IsTopologicalGroup.rightUniformSpace (G ⧸ K)
  have _ : (uniformity (G ⧸ K)).IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
  have hMet : MetrizableSpace (G ⧸ K) := UniformSpace.metrizableSpace
  have _ : SigmaCompactSpace (G ⧸ K) :=
    ⟨⟨fun n ↦ π '' compactCovering G n,
      fun n ↦ (isCompact_compactCovering G n).image QuotientGroup.continuous_mk,
      by rw [← Set.image_iUnion, iUnion_compactCovering, Set.image_univ,
        QuotientGroup.mk_surjective.range_eq]⟩⟩
  have hSC : SecondCountableTopology (G ⧸ K) := inferInstance
  exact ⟨K, hK_comp, hK_norm, hK_sub, hMet, hSC, inferInstance, inferInstance⟩

/-- Any quotient of an almost-connected topological group by a normal subgroup is again
almost-connected. -/
theorem isAlmostConnected_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) [K.Normal] (hAC : IsAlmostConnected G) :
    IsAlmostConnected (G ⧸ K) := by
  have _ : CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G) :=
    (isAlmostConnected_iff G).mp hAC
  let πK : G →* G ⧸ K := QuotientGroup.mk' K
  let πQ : (G ⧸ K) →* (G ⧸ K) ⧸ Subgroup.connectedComponentOfOne (G ⧸ K) :=
    QuotientGroup.mk' _
  have hle : Subgroup.connectedComponentOfOne G ≤ (πQ.comp πK).ker := by
    intro g hg
    change QuotientGroup.mk (πK g) = 1
    rw [QuotientGroup.eq_one_iff]
    have himg : IsPreconnected (πK '' connectedComponent (1 : G)) :=
      isPreconnected_connectedComponent.image πK QuotientGroup.continuous_mk.continuousOn
    exact himg.subset_connectedComponent ⟨1, mem_connectedComponent, map_one πK⟩ ⟨g, hg, rfl⟩
  let φ : G ⧸ Subgroup.connectedComponentOfOne G →*
      (G ⧸ K) ⧸ Subgroup.connectedComponentOfOne (G ⧸ K) :=
    QuotientGroup.lift _ (πQ.comp πK) fun g hg ↦ hle hg
  have hq : IsQuotientMap (QuotientGroup.mk : G → G ⧸ Subgroup.connectedComponentOfOne G) :=
    QuotientGroup.isOpenMap_coe.isQuotientMap QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective
  have hφ_cont : Continuous φ :=
    hq.continuous_iff.mpr (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk)
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨QuotientGroup.mk g, rfl⟩
  refine (isAlmostConnected_iff (G ⧸ K)).mpr ⟨?_⟩
  rw [← hφ_surj.range_eq]
  exact isCompact_range hφ_cont

/-- Pulling back a Lie-quotient kernel along a compact-kernel quotient map produces a Lie-quotient
kernel in the ambient locally compact Hausdorff group. -/
theorem exists_isLieQuotientKernel_of_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {K : Subgroup G} [K.Normal] (hK : CompactSpace K)
    {M : Subgroup (G ⧸ K)} (hM : M.IsLieQuotientKernel) :
    (M.comap (QuotientGroup.mk' K)).IsLieQuotientKernel := by
  let π : G →* G ⧸ K := QuotientGroup.mk' K
  let N : Subgroup G := M.comap π
  have hN_norm : N.Normal := hM.normal.comap π
  have hK_comp_set : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr hK
  have hM_comp_set : IsCompact (M : Set (G ⧸ K)) := isCompact_iff_compactSpace.mpr hM.compactSpace
  have hK_closed : IsClosed (K : Set G) := hK_comp_set.isClosed
  have _ : IsClosed (K : Set G) := hK_closed
  have _ : T2Space (G ⧸ K) := inferInstance
  have hN_closed : IsClosed (N : Set G) :=
    hM_comp_set.isClosed.preimage QuotientGroup.continuous_mk
  have hN_comp_set : IsCompact (N : Set G) := by
    have hcov : ∀ q ∈ (M : Set (G ⧸ K)), ∃ W : Set G, IsOpen W ∧ IsCompact (closure W) ∧
        q ∈ π '' W := by
      intro q _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds g
      obtain ⟨W, hWC, hW_open, hgW⟩ := mem_nhds_iff.mp hC_nhds
      exact ⟨W, hW_open, hC_comp.of_isClosed_subset isClosed_closure
        (closure_minimal hWC hC_comp.isClosed), ⟨g, hgW, rfl⟩⟩
    choose W hW_open hW_comp hqW using hcov
    have hM_cov : (M : Set (G ⧸ K)) ⊆ ⋃ q : M, π '' W q.val q.property :=
      fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hqW q hq⟩
    obtain ⟨s, hs⟩ := hM_comp_set.elim_finite_subcover (fun q : M ↦ π '' W q.val q.property)
      (fun q ↦ QuotientGroup.isOpenMap_coe _ (hW_open q.val q.property)) hM_cov
    have hN_sub : (N : Set G) ⊆ ⋃ q ∈ s, closure (W q.val q.property) * (K : Set G) := by
      intro g hg
      obtain ⟨q, hqs, x, hxW, hxq⟩ := Set.mem_iUnion₂.mp (hs hg)
      have hxk : x⁻¹ * g ∈ K := QuotientGroup.eq.mp hxq
      refine Set.mem_iUnion₂.mpr ⟨q, hqs, x, subset_closure hxW, x⁻¹ * g, hxk, by simp⟩
    have hbig : IsCompact (⋃ q ∈ s, closure (W q.val q.property) * (K : Set G)) :=
      s.isCompact_biUnion fun q _ ↦ (hW_comp q.val q.property).mul hK_comp_set
    exact hbig.of_isClosed_subset hN_closed hN_sub
  have hN_comp : CompactSpace N := isCompact_iff_compactSpace.mp hN_comp_set
  have _ : M.Normal := hM.normal
  let ψ : G ⧸ N →* (G ⧸ K) ⧸ M :=
    QuotientGroup.lift N ((QuotientGroup.mk' M).comp π) fun g hg ↦
      (QuotientGroup.eq_one_iff (π g)).mpr hg
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [QuotientGroup.eq_one_iff]
      exact (QuotientGroup.eq_one_iff (π g)).mp hq
    · intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨QuotientGroup.mk g, rfl⟩
  have hqN : IsQuotientMap (QuotientGroup.mk : G → G ⧸ N) :=
    QuotientGroup.isOpenMap_coe.isQuotientMap QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective
  have hψ_cont : Continuous ψ :=
    hqN.continuous_iff.mpr (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk)
  have hψ_open : IsOpenMap ψ := by
    intro U hU
    have hU' : IsOpen ((QuotientGroup.mk : G → G ⧸ N) ⁻¹' U) :=
      hU.preimage QuotientGroup.continuous_mk
    have heq : ψ '' U =
        (QuotientGroup.mk : G ⧸ K → (G ⧸ K) ⧸ M) ''
          (π '' ((QuotientGroup.mk : G → G ⧸ N) ⁻¹' U)) := by
      ext z
      constructor
      · rintro ⟨q, hqU, rfl⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨π g, ⟨g, hqU, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨g, hgU, rfl⟩, rfl⟩
        exact ⟨QuotientGroup.mk g, hgU, rfl⟩
    rw [heq]
    exact QuotientGroup.isOpenMap_coe _ (QuotientGroup.isOpenMap_coe _ hU')
  let e : (G ⧸ N) ≃ₜ* ((G ⧸ K) ⧸ M) :=
    { toMulEquiv := MulEquiv.ofBijective ψ hψ_bij
      continuous_toFun := hψ_cont
      continuous_invFun := (Equiv.ofBijective ψ hψ_bij).continuous_symm_iff.mpr hψ_open }
  exact ⟨hN_comp, hN_norm, hM.isFiniteDimRealLieGroup.of_continuousMulEquiv e⟩

end KakutaniKodaira

end TopologicalGroup
