/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.OpenMapping.Webbed

import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.Topology

/-!
# Nonmeagre-Range Open Mapping Theorem for Webbed and Fréchet Spaces

This module proves the nonmeagre-range open mapping theorem (generalizing Rudin's open mapping
theorem to webbed locally convex domains and specializing to Fréchet domains): any continuous
$\mathbb{K}$-linear map $S \colon E \to F$ from a webbed (in particular, Fréchet) locally convex
space $E$ into a Hausdorff first-countable topological vector space $F$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ whose range is nonmeagre in $F$ is automatically
surjective and an open mapping (and forces $F$ to be a Baire space). In particular, the range of
any such continuous linear map is either all of $F$ or meagre in $F$.

## Main declarations

- `baireSpace_of_not_isMeagre_univ`: a real topological vector space that is nonmeagre in itself is
  a Baire space.
- `IsFrechetSpace.webbedSpace`: every Fréchet space over
  $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is webbed.
- `LinearMap.surjective_of_not_isMeagre_range_webbed`,
  `LinearMap.isOpenMap_of_not_isMeagre_range_webbed`,
  `ContinuousLinearMap.surjective_of_not_isMeagre_range_webbed`,
  `ContinuousLinearMap.isOpenMap_of_not_isMeagre_range_webbed`,
  `ContinuousLinearMap.range_eq_top_or_isMeagre_webbed`: nonmeagre-range surjectivity, openness,
  and surjective-or-meagre dichotomy for webbed domains.
- `LinearMap.surjective_of_not_isMeagre_range_frechet`,
  `LinearMap.isOpenMap_of_not_isMeagre_range_frechet`,
  `ContinuousLinearMap.surjective_of_not_isMeagre_range_frechet`,
  `ContinuousLinearMap.isOpenMap_of_not_isMeagre_range_frechet`,
  `ContinuousLinearMap.range_eq_top_or_isMeagre_frechet`: Fréchet-domain specializations.
- `exists_not_isMeagre_range_surjective_isOpenMap_frechet`,
  `exists_isMeagre_range_not_surjective_frechet`: nontrivial positive and sharpness witnesses.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ComplexOrder Pointwise

section InternalHelpers

private lemma AbsConvex.linear_image {𝕜 E F : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {s : Set E} (hs : AbsConvex 𝕜 s) (f : E →ₗ[𝕜] F) : AbsConvex 𝕜 (f '' s) :=
  ⟨by rintro c hc _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨c • x, hs.1 c hc (smul_mem_smul_set hx), f.map_smul c x⟩,
   hs.2.linear_image f⟩

private lemma closure_mem_nhds_zero_of_absConvex_not_isMeagre
    {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] {A : Set F}
    (hA_abs : AbsConvex 𝕜 A) (hA_nm : ¬ IsMeagre A) :
    closure A ∈ 𝓝 (0 : F) := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have hne : (interior (closure A)).Nonempty := ne_empty_iff_nonempty.mp fun h ↦
    hA_nm (isMeagre_iff_countable_union_isNowhereDense.mpr
      ⟨{A}, by simp [IsNowhereDense, h], countable_singleton A, by simp⟩)
  have hsymm : ∀ x ∈ closure A, -x ∈ closure A := fun _ hx ↦ by
    simpa using hA_abs.1.closure.smul_mem (a := (-1 : 𝕜)) (by simp) hx
  exact mem_interior_iff_mem_nhds.mp
    (((hA_abs.2.lift ℝ).closure.zero_mem_interior_iff_interior_nonempty hsymm).mpr hne)

private lemma exists_nonmeagre_image_strand
    {𝕜 E F : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (W : CompletingWeb 𝕜 E) (S : E →ₗ[𝕜] F) (hnm : ¬ IsMeagre (Set.range S)) :
    ∃ s : ℕ → ℕ, ∀ k : ℕ, ¬ IsMeagre (S '' W.strand s k) := by
  classical
  have h0_ex : ∃ n₀ : ℕ, ¬ IsMeagre (S '' W.sets 0 (fun _ ↦ n₀)) := by
    by_contra! hall
    have hcov : (⋃ n₀ : ℕ, S '' W.sets 0 (fun _ ↦ n₀)) = Set.range S := by
      rw [← image_iUnion, W.iUnion_zero, image_univ]
    exact hnm (hcov ▸ isMeagre_iUnion hall)
  have hstep : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ), ¬ IsMeagre (S '' W.sets k t) →
      ∃ n : ℕ, ¬ IsMeagre (S '' W.sets (k + 1) (Fin.snoc t n)) := fun k t hknm ↦ by
    by_contra! hall
    rw [← W.iUnion_succ, image_iUnion] at hknm
    exact hknm (isMeagre_iUnion hall)
  let build : ∀ k : ℕ, {t : Fin (k + 1) → ℕ // ¬ IsMeagre (S '' W.sets k t)} :=
    Nat.rec ⟨fun _ ↦ h0_ex.choose, h0_ex.choose_spec⟩ fun k prev ↦
      ⟨Fin.snoc prev.val (hstep k prev.val prev.property).choose,
          (hstep k prev.val prev.property).choose_spec⟩
  let s : ℕ → ℕ := fun k ↦ (build k).val (Fin.last k)
  have hbuild_eq : ∀ (k : ℕ) (i : Fin (k + 1)), (build k).val i = s i := fun k ↦ by
    induction k with
    | zero => intro i; fin_cases i; rfl
    | succ k ih =>
      refine Fin.lastCases rfl fun j ↦ ?_
      change Fin.snoc (α := fun _ ↦ ℕ) (build k).val _ j.castSucc = s j
      rw [Fin.snoc_castSucc, ih j]
  refine ⟨s, fun k ↦ ?_⟩
  have hfun : (fun i : Fin (k + 1) ↦ s i) = (build k).val := funext fun i ↦ (hbuild_eq k i).symm
  rw [W.strand_apply, hfun]; exact (build k).property

end InternalHelpers

section Foundations

/-- A real topological vector space that is nonmeagre in itself is a Baire space. -/
theorem baireSpace_of_not_isMeagre_univ {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (hnm : ¬ IsMeagre (univ : Set F)) : BaireSpace F := by
  refine baireSpace_iff_interior_iUnion_eq_empty.mpr fun f _ hnd ↦ ?_
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := ne_empty_iff_nonempty.mp hne
  let M : Set F := ⋃ n, f n
  have hM_meagre : IsMeagre M := isMeagre_iUnion fun n ↦
    isMeagre_iff_countable_union_isNowhereDense.mpr
      ⟨{f n}, by simp [hnd n], countable_singleton (f n), by simp⟩
  let φ : ℕ → F ≃ₜ F := fun n ↦
    (Homeomorph.smulOfNeZero (((n : ℝ) + 1)⁻¹) (by positivity)).trans (Homeomorph.addLeft x₀)
  have hcov : (univ : Set F) ⊆ ⋃ n : ℕ, φ n ⁻¹' M := fun y _ ↦ by
    have htend : Tendsto (fun n : ℕ ↦ φ n y) atTop (𝓝 x₀) := by
      have h0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ) • y)
          atTop (𝓝 ((0 : ℝ) • y)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).smul_const y
      simpa [φ] using tendsto_const_nhds.add h0
    obtain ⟨n, hn⟩ := (htend.eventually_mem (isOpen_interior.mem_nhds hx₀)).exists
    exact mem_iUnion.mpr ⟨n, mem_preimage.mpr (interior_subset hn)⟩
  have hU_meagre : IsMeagre (⋃ n : ℕ, φ n ⁻¹' M) :=
    isMeagre_iUnion fun n ↦ hM_meagre.preimage_of_isOpenMap (φ n).continuous (φ n).isOpenMap
  exact hnm (hU_meagre.mono hcov)

/-- Every Fréchet space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is webbed. -/
theorem IsFrechetSpace.webbedSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [h : IsFrechetSpace 𝕜 E] :
    WebbedSpace 𝕜 E := by
  have := h.isUniformAddGroup
  have := h.firstCountableTopology
  have := h.completeSpace
  let _ : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  exact WebbedSpace.of_complete_firstCountable_polynormable

end Foundations

section WebbedNonmeagre

section WebbedSurjective
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [WebbedSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [T2Space F] [FirstCountableTopology F]

/-- **Nonmeagre-Range Surjectivity Theorem (webbed domain)**: if $S \colon E \to F$ is a continuous
$\mathbb{K}$-linear map from a webbed space $E$ into a Hausdorff first-countable topological vector
space $F$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ whose range is nonmeagre in $F$, then
$S$ is surjective. -/
theorem LinearMap.surjective_of_not_isMeagre_range_webbed
    {S : E →ₗ[𝕜] F} (hS_cont : Continuous S) (hnm : ¬ IsMeagre (Set.range S)) :
    Surjective S := by
  classical
  let _ : Module ℝ F := Module.restrictScalars ℝ 𝕜 F
  have _ : IsScalarTower ℝ 𝕜 F := IsScalarTower.restrictScalars ℝ 𝕜 F
  have _ : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  obtain ⟨W⟩ := WebbedSpace.nonempty_completingWeb (𝕜 := 𝕜) (E := E)
  obtain ⟨s, hs_nm⟩ := exists_nonmeagre_image_strand W S hnm
  let A : ℕ → Set F := fun k ↦ S '' W.strand s k
  have hA_abs : ∀ k, AbsConvex 𝕜 (A k) := fun k ↦ by
    simpa [A, W.strand_apply] using (W.absConvex k (fun i ↦ s i)).linear_image S
  obtain ⟨lam, hlam_pos, hlam_sum⟩ := W.exists_pos_summable s
  obtain ⟨B, hB_basis, -⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero F
  let α : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1) * lam k
  have hα_pos : ∀ k, 0 < α k := fun k ↦ mul_pos (by positivity) (hlam_pos k)
  let M : ℕ → Set F := fun k ↦ (α k : 𝕜) • A k
  have hclM_nhds : ∀ k, closure (M k) ∈ 𝓝 (0 : F) := fun k ↦ by
    have hα_ne : (α k : 𝕜) ≠ 0 := by exact_mod_cast (hα_pos k).ne'
    exact mem_of_superset ((set_smul_mem_nhds_zero_iff hα_ne).mpr
      (closure_mem_nhds_zero_of_absConvex_not_isMeagre (hA_abs k) (hs_nm k)))
      ((Homeomorph.smulOfNeZero (α k : 𝕜) hα_ne).image_closure (A k)).subset
  have hsub : closure (M 0) ⊆ (LinearMap.range S : Set F) := fun y hy ↦ by
    have hstep_choice : ∀ (j : ℕ) (r : F), r ∈ closure (M j) →
        ∃ u ∈ W.strand s j,
          r - (α j : 𝕜) • S u ∈ closure (M (j + 1)) ∩ B j := fun j r hr ↦ by
      have hW_nhds : (fun z ↦ r - z) ⁻¹' (closure (M (j + 1)) ∩ B j) ∈ 𝓝 r :=
        (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using inter_mem (hclM_nhds (j + 1)) (hB_basis.mem_of_mem trivial))
      obtain ⟨_, hw_in, _, ⟨u, huW, rfl⟩, rfl⟩ := mem_closure_iff_nhds.mp hr _ hW_nhds
      exact ⟨u, huW, hw_in⟩
    let stepRec : ∀ j : ℕ, {r : F // r ∈ closure (M j)} :=
      Nat.rec ⟨y, hy⟩ fun j prev ↦
        ⟨prev.val - (α j : 𝕜) • S (hstep_choice j prev.val prev.property).choose,
         (hstep_choice j prev.val prev.property).choose_spec.2.1⟩
    let useq : ℕ → E := fun j ↦ (hstep_choice j (stepRec j).val (stepRec j).property).choose
    have huseq_W : ∀ j, useq j ∈ W.sets j (fun i ↦ s i) := fun j ↦
      (W.strand_apply s j) ▸ (hstep_choice j (stepRec j).val (stepRec j).property).choose_spec.1
    have htele :
        ∀ n : ℕ, y - ∑ j ∈ Finset.range n, (α j : 𝕜) • S (useq j) = (stepRec n).val :=
      Nat.rec (by simp [stepRec]) fun n ih ↦ by rw [Finset.sum_range_succ, ← sub_sub, ih]
    have hconv_y : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (α j : 𝕜) • S (useq j))
        atTop (𝓝 y) := by
      have hdiff :
          Tendsto (fun j ↦ y - ∑ i ∈ Finset.range (j + 1), (α i : 𝕜) • S (useq i))
            atTop (𝓝 0) := by
        simp_rw [htele]
        exact hB_basis.toHasBasis.tendsto_right_iff.mpr fun i _ ↦ eventually_atTop.mpr
          ⟨i, fun j hj ↦ hB_basis.antitone hj
            (hstep_choice j (stepRec j).val (stepRec j).property).choose_spec.2.2⟩
      have h1 :
          Tendsto (fun j ↦ y - (y - ∑ i ∈ Finset.range (j + 1), (α i : 𝕜) • S (useq i)))
            atTop (𝓝 (y - 0)) := tendsto_const_nhds.sub hdiff
      simp only [sub_sub_cancel, sub_zero] at h1
      exact (tendsto_add_atTop_iff_nat 1).mp h1
    have hα_le : ∀ j, ‖(α j : 𝕜)‖ ≤ lam j := fun j ↦ by
      rw [RCLike.norm_ofReal, abs_of_pos (hα_pos j)]
      exact mul_le_of_le_one_left (hlam_pos j).le (pow_le_one₀ (by positivity) (by norm_num))
    obtain ⟨x, hx_sum⟩ := hlam_sum useq (fun j ↦ (α j : 𝕜)) huseq_W hα_le
    have hS_sum : HasSum (fun j ↦ (α j : 𝕜) • S (useq j)) (S x) := by
      have hmap : HasSum (fun j ↦ S ((α j : 𝕜) • useq j)) (S x) :=
        hx_sum.map S.toAddMonoidHom hS_cont
      have heq :
          (fun j ↦ S ((α j : 𝕜) • useq j)) = fun j ↦ (α j : 𝕜) • S (useq j) :=
        funext fun j ↦ S.map_smul (α j : 𝕜) (useq j)
      exact heq ▸ hmap
    have hy_eq : y = S x := tendsto_nhds_unique hconv_y hS_sum.tendsto_sum_nat
    exact ⟨x, hy_eq.symm⟩
  exact (absorbent_nhds_zero (hclM_nhds 0)).subset_range_iff_surjective.mp hsub

/-- Bundled `ContinuousLinearMap` form of `LinearMap.surjective_of_not_isMeagre_range_webbed`. -/
theorem ContinuousLinearMap.surjective_of_not_isMeagre_range_webbed
    (S : E →L[𝕜] F) (hnm : ¬ IsMeagre (Set.range S)) : Surjective S :=
  S.toLinearMap.surjective_of_not_isMeagre_range_webbed S.continuous hnm

/-- **Surjective-or-Meagre Dichotomy (webbed domain)**: the range of a continuous
$\mathbb{K}$-linear map from a webbed space into a Hausdorff first-countable topological vector
space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is either the whole codomain or meagre. -/
theorem ContinuousLinearMap.range_eq_top_or_isMeagre_webbed (S : E →L[𝕜] F) :
    LinearMap.range S.toLinearMap = ⊤ ∨ IsMeagre (Set.range S) := by
  by_cases h : IsMeagre (Set.range S)
  · exact Or.inr h
  · exact Or.inl (LinearMap.range_eq_top.mpr (S.surjective_of_not_isMeagre_range_webbed h))

end WebbedSurjective

section WebbedOpenMapping
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [WebbedSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [T2Space F] [FirstCountableTopology F]

/-- **Nonmeagre-Range Open Mapping Theorem (webbed locally convex domain)**: if $S \colon E \to F$
is a continuous $\mathbb{K}$-linear map from a webbed locally convex space $E$ into a Hausdorff
first-countable topological vector space $F$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ whose
range is nonmeagre in $F$, then $S$ is an open mapping. -/
theorem LinearMap.isOpenMap_of_not_isMeagre_range_webbed
    {S : E →ₗ[𝕜] F} (hS_cont : Continuous S) (hnm : ¬ IsMeagre (Set.range S)) :
    IsOpenMap S := by
  let _ : Module ℝ F := Module.restrictScalars ℝ 𝕜 F
  have _ : IsScalarTower ℝ 𝕜 F := IsScalarTower.restrictScalars ℝ 𝕜 F
  have _ : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have _ : BaireSpace F := baireSpace_of_not_isMeagre_univ fun hu ↦ hnm (hu.mono (subset_univ _))
  exact LinearMap.isOpenMap_of_webbedSpace hS_cont
    (LinearMap.surjective_of_not_isMeagre_range_webbed hS_cont hnm)

/-- Bundled `ContinuousLinearMap` form of `LinearMap.isOpenMap_of_not_isMeagre_range_webbed`. -/
theorem ContinuousLinearMap.isOpenMap_of_not_isMeagre_range_webbed
    (S : E →L[𝕜] F) (hnm : ¬ IsMeagre (Set.range S)) : IsOpenMap S :=
  S.toLinearMap.isOpenMap_of_not_isMeagre_range_webbed S.continuous hnm

end WebbedOpenMapping

end WebbedNonmeagre

section FrechetNonmeagre
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE : IsFrechetSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [T2Space F] [FirstCountableTopology F]

/-- **Nonmeagre-Range Surjectivity Theorem (Fréchet domain)**: a continuous $\mathbb{K}$-linear map
from a Fréchet space $E$ into a Hausdorff first-countable topological vector space $F$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with nonmeagre range is surjective. -/
theorem LinearMap.surjective_of_not_isMeagre_range_frechet
    {S : E →ₗ[𝕜] F} (hS_cont : Continuous S) (hnm : ¬ IsMeagre (Set.range S)) :
    Surjective S := by
  have _ : WebbedSpace 𝕜 E := hE.webbedSpace
  exact S.surjective_of_not_isMeagre_range_webbed hS_cont hnm

/-- **Nonmeagre-Range Open Mapping Theorem (Fréchet domain)**: a continuous $\mathbb{K}$-linear map
from a Fréchet space $E$ into a Hausdorff first-countable topological vector space $F$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with nonmeagre range is an open mapping. -/
theorem LinearMap.isOpenMap_of_not_isMeagre_range_frechet
    {S : E →ₗ[𝕜] F} (hS_cont : Continuous S) (hnm : ¬ IsMeagre (Set.range S)) :
    IsOpenMap S := by
  have _ := hE.isUniformAddGroup
  have _ : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let _ : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have _ : LocallyConvexSpace ℝ E := hE.locallyConvexSpace
  have _ : WebbedSpace 𝕜 E := hE.webbedSpace
  exact S.isOpenMap_of_not_isMeagre_range_webbed hS_cont hnm

/-- Bundled `ContinuousLinearMap` form of `LinearMap.surjective_of_not_isMeagre_range_frechet`. -/
theorem ContinuousLinearMap.surjective_of_not_isMeagre_range_frechet
    (S : E →L[𝕜] F) (hnm : ¬ IsMeagre (Set.range S)) : Surjective S :=
  S.toLinearMap.surjective_of_not_isMeagre_range_frechet S.continuous hnm

/-- Bundled `ContinuousLinearMap` form of `LinearMap.isOpenMap_of_not_isMeagre_range_frechet`. -/
theorem ContinuousLinearMap.isOpenMap_of_not_isMeagre_range_frechet
    (S : E →L[𝕜] F) (hnm : ¬ IsMeagre (Set.range S)) : IsOpenMap S :=
  S.toLinearMap.isOpenMap_of_not_isMeagre_range_frechet S.continuous hnm

/-- **Surjective-or-Meagre Dichotomy (Fréchet domain)**: the range of a continuous
$\mathbb{K}$-linear map from a Fréchet space into a Hausdorff first-countable topological vector
space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is either the whole codomain or meagre. -/
theorem ContinuousLinearMap.range_eq_top_or_isMeagre_frechet (S : E →L[𝕜] F) :
    LinearMap.range S.toLinearMap = ⊤ ∨ IsMeagre (Set.range S) := by
  have _ : WebbedSpace 𝕜 E := hE.webbedSpace
  exact S.range_eq_top_or_isMeagre_webbed

end FrechetNonmeagre

section Witnesses

/-- Positive nontrivial witness for the Fréchet nonmeagre-range open mapping theorem: the identity
operator on $\mathbb{R}$ has nonmeagre range and is surjective and open. -/
theorem exists_not_isMeagre_range_surjective_isOpenMap_frechet :
    Nontrivial ℝ ∧
      ∃ S : ℝ →L[ℝ] ℝ, ¬ IsMeagre (Set.range S) ∧ Surjective S ∧ IsOpenMap S := by
  have _ : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  let S : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hnm : ¬ IsMeagre (Set.range S) := by
    rw [show Set.range S = univ from range_id]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  exact ⟨inferInstance, S, hnm, S.surjective_of_not_isMeagre_range_frechet hnm,
    S.isOpenMap_of_not_isMeagre_range_frechet hnm⟩

/-- Sharpness witness showing nonmeagreness is necessary: the canonical coordinate inclusion
$x \mapsto (x, 0)$ from $\mathbb{R}$ into $\mathbb{R} \times \mathbb{R}$ has meagre range and is
neither surjective nor open. -/
theorem exists_isMeagre_range_not_surjective_frechet :
    Nontrivial ℝ ∧ Nontrivial (ℝ × ℝ) ∧
      ∃ S : ℝ →L[ℝ] ℝ × ℝ,
        IsMeagre (Set.range S) ∧ ¬ Surjective S ∧ ¬ IsOpenMap S := by
  let S : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hrange : Set.range S = {p : ℝ × ℝ | p.2 = 0} := by
    ext ⟨x, y⟩
    simp only [S, mem_range, ContinuousLinearMap.inl_apply, Prod.mk.injEq, exists_eq_left,
      mem_ofPred_eq]
    exact eq_comm
  have hclosed : IsClosed (Set.range S) := by
    rw [hrange]
    exact isClosed_eq continuous_snd continuous_const
  have hint : interior (Set.range S) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hmem : (p.1, p.2 + ε / 2) ∈ Set.range S :=
      interior_subset (hball (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
          Real.dist_eq, show p.2 + ε / 2 - p.2 = ε / 2 by ring,
          abs_of_pos (half_pos hε)]
        exact half_lt_self hε))
    have hp2 : p.2 = 0 := by
      have hp_mem : p ∈ Set.range S := interior_subset hp
      rwa [hrange] at hp_mem
    have hmem2 : p.2 + ε / 2 = 0 := by rwa [hrange] at hmem
    linarith
  have hmeagre : IsMeagre (Set.range S) :=
    isMeagre_iff_countable_union_isNowhereDense.mpr
      ⟨{Set.range S}, by
        simp only [mem_singleton_iff, forall_eq, IsNowhereDense, hclosed.closure_eq, hint],
        countable_singleton _, by simp⟩
  have hnot_surj : ¬ Surjective S := fun h ↦ by
    obtain ⟨x, hx⟩ := h (0, 1)
    have h01 : (0 : ℝ) = 1 := congr_arg Prod.snd hx
    exact zero_ne_one h01
  have hnot_open : ¬ IsOpenMap S := fun h ↦ by
    have hopen : IsOpen (Set.range S) := by
      rw [← image_univ]
      exact h univ isOpen_univ
    have h0 : (0, (0 : ℝ)) ∈ interior (Set.range S) := by
      rw [hopen.interior_eq]
      exact ⟨0, rfl⟩
    rw [hint] at h0
    exact h0
  exact ⟨inferInstance, inferInstance, S, hmeagre, hnot_surj, hnot_open⟩

end Witnesses
