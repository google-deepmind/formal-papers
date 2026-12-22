/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.UniformSpace.CompleteSeparated
import TauCeti.Analysis.LocallyConvex.Separation

/-!
# Continuous Seminorm Extension, Complete Embeddings, and Bornology Helpers

This module provides reusable locally convex analysis primitives for extending continuous seminorms
along topological embeddings and controlling bounded subsets and closed embeddings:

1. **Infimal-convolution seminorm extension (`Seminorm.extendOfDominated`)**: given a linear map
   $j \colon F \to G$, a seminorm $p$ on $F$, and a seminorm $q$ on $G$ dominating $p \circ j$,
   the infimal convolution $\tilde{p}(y) = \inf_{x \in F} (p(x) + q(y - j(x)))$ defines a seminorm
   on $G$ satisfying $\tilde{p} \le q$ and $\tilde{p} \circ j = p$.
2. **Continuous seminorm extension and point separation**: along any topologically inducing linear
   map $j \colon F \to G$ into a locally convex space $G$ over $\mathbb{K} \in \{\mathbb{R},
   \mathbb{C}\}$, every continuous seminorm $p$ on $F$ extends to a continuous seminorm on $G$, and
   for any $y_0 \notin \overline{\mathrm{range}(j)}$ and $C \in \mathbb{R}$ the extension can be
   chosen with $\tilde{p}(y_0) \ge C$.
3. **Closed embeddings and boundedness along embeddings**: a topological linear embedding from a
   complete uniform additive group into a Hausdorff topological additive group is a closed
   embedding; von Neumann boundedness reflects along inducing linear maps.

## Main declarations

- `Seminorm.extendOfDominated`, `Seminorm.extendOfDominated_def`,
  `Seminorm.extendOfDominated_apply_le`, `Seminorm.extendOfDominated_le`,
  `Seminorm.le_extendOfDominated`, `Seminorm.extendOfDominated_apply_map`,
  `Seminorm.extendOfDominated_comp`, `Seminorm.continuous_extendOfDominated`
- `Seminorm.exists_continuous_le_comp_of_isInducing`,
  `Seminorm.exists_continuous_extension_of_isInducing`,
  `Seminorm.exists_continuous_extension_ge_of_not_mem_closure`
- `LocallyConvex.isClosedEmbedding_of_isEmbedding_of_completeSpace`
- `Bornology.IsVonNBounded.of_isInducing_image`,
  `Bornology.IsVonNBounded.preimage_of_isInducing`
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder NNReal

namespace Seminorm

section InfimalConvolution

variable {𝕜 F G : Type*} [NormedField 𝕜]
  [AddCommGroup F] [Module 𝕜 F] [AddCommGroup G] [Module 𝕜 G]

private lemma bddBelow_infConvRange (j : F →ₗ[𝕜] G) (p : Seminorm 𝕜 F) (q : Seminorm 𝕜 G) (y : G) :
    BddBelow (range fun x : F ↦ p x + q (y - j x)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact add_nonneg (apply_nonneg p x) (apply_nonneg q _)⟩

private lemma nonempty_infConvRange (j : F →ₗ[𝕜] G) (p : Seminorm 𝕜 F) (q : Seminorm 𝕜 G)
    (y : G) : (range fun x : F ↦ p x + q (y - j x)).Nonempty :=
  ⟨p 0 + q (y - j 0), 0, rfl⟩

/-- The **infimal-convolution extension** of a seminorm `p` on `F` along a linear map
`j : F →ₗ[𝕜] G` dominated by `q : Seminorm 𝕜 G` (`p ≤ q.comp j`), defined by
`y ↦ sInf { p x + q (y - j x) | x : F }`. -/
noncomputable def extendOfDominated (j : F →ₗ[𝕜] G) (p : Seminorm 𝕜 F) (q : Seminorm 𝕜 G)
    (_hpq : p ≤ q.comp j) : Seminorm 𝕜 G where
  toFun y := sInf (range fun x : F ↦ p x + q (y - j x))
  map_zero' := by
    refine le_antisymm ?_ (le_csInf (nonempty_infConvRange j p q 0) ?_)
    · exact (csInf_le (bddBelow_infConvRange j p q 0) ⟨0, rfl⟩).trans_eq (by simp)
    · rintro _ ⟨x, rfl⟩; exact add_nonneg (apply_nonneg p x) (apply_nonneg q _)
  add_le' y₁ y₂ := by
    have hstep : ∀ x₁ : F,
        sInf (range fun x : F ↦ p x + q (y₁ + y₂ - j x)) - (p x₁ + q (y₁ - j x₁)) ≤
          sInf (range fun x : F ↦ p x + q (y₂ - j x)) := fun x₁ ↦ by
      refine le_csInf (nonempty_infConvRange j p q y₂) ?_
      rintro _ ⟨x₂, rfl⟩
      have hle : sInf (range fun x : F ↦ p x + q (y₁ + y₂ - j x)) ≤
          p (x₁ + x₂) + q (y₁ + y₂ - j (x₁ + x₂)) :=
        csInf_le (bddBelow_infConvRange j p q (y₁ + y₂)) ⟨x₁ + x₂, rfl⟩
      have hp_add : p (x₁ + x₂) ≤ p x₁ + p x₂ := map_add_le_add p x₁ x₂
      have hq_add : q (y₁ + y₂ - j (x₁ + x₂)) ≤ q (y₁ - j x₁) + q (y₂ - j x₂) := by
        rw [map_add, show y₁ + y₂ - (j x₁ + j x₂) = (y₁ - j x₁) + (y₂ - j x₂) by abel]
        exact map_add_le_add q _ _
      linarith
    have h₁ : sInf (range fun x : F ↦ p x + q (y₁ + y₂ - j x)) -
        sInf (range fun x : F ↦ p x + q (y₂ - j x)) ≤
        sInf (range fun x : F ↦ p x + q (y₁ - j x)) := by
      refine le_csInf (nonempty_infConvRange j p q y₁) ?_
      rintro _ ⟨x₁, rfl⟩
      linarith [hstep x₁]
    linarith
  neg' y := by
    have hset : (range fun x : F ↦ p x + q (-y - j x)) =
        (range fun x : F ↦ p x + q (y - j x)) := by
      ext r
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨-x, ?_⟩
        dsimp only
        rw [map_neg_eq_map p, map_neg, show y - -j x = -(-y - j x) by abel, map_neg_eq_map q]
      · rintro ⟨x, rfl⟩
        refine ⟨-x, ?_⟩
        dsimp only
        rw [map_neg_eq_map p, map_neg, show -y - -j x = -(y - j x) by abel, map_neg_eq_map q]
    rw [hset]
  smul' c y := by
    by_cases hc : c = 0
    · subst hc
      simp only [zero_smul, norm_zero, zero_mul]
      refine le_antisymm ?_ (le_csInf (nonempty_infConvRange j p q 0) ?_)
      · exact (csInf_le (bddBelow_infConvRange j p q 0) ⟨0, rfl⟩).trans_eq (by simp)
      · rintro _ ⟨x, rfl⟩; exact add_nonneg (apply_nonneg p x) (apply_nonneg q _)
    · have hset : (range fun x : F ↦ p x + q (c • y - j x)) =
          (‖c‖ * ·) '' (range fun x : F ↦ p x + q (y - j x)) := by
        ext r
        constructor
        · rintro ⟨x, rfl⟩
          refine ⟨p (c⁻¹ • x) + q (y - j (c⁻¹ • x)), ⟨c⁻¹ • x, rfl⟩, ?_⟩
          have hmul : ‖c‖ * ‖c⁻¹‖ = 1 := by
            rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc)]
          have hp_eq : ‖c‖ * p (c⁻¹ • x) = p x := by
            rw [map_smul_eq_mul, ← mul_assoc, hmul, one_mul]
          have hq_eq : ‖c‖ * q (y - j (c⁻¹ • x)) = q (c • y - j x) := by
            rw [← map_smul_eq_mul, smul_sub, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
          dsimp only
          rw [mul_add, hp_eq, hq_eq]
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          refine ⟨c • x, ?_⟩
          dsimp only
          rw [map_smul_eq_mul, map_smul, ← smul_sub, map_smul_eq_mul, mul_add]
      rw [hset]
      exact Real.sInf_smul_of_nonneg (norm_nonneg c) _

/-- Definitional unfolding of `Seminorm.extendOfDominated`. -/
theorem extendOfDominated_def (j : F →ₗ[𝕜] G) (p : Seminorm 𝕜 F) (q : Seminorm 𝕜 G)
    (hpq : p ≤ q.comp j) (y : G) :
    p.extendOfDominated j q hpq y = sInf (range fun x : F ↦ p x + q (y - j x)) := rfl

/-- Upper bound on `Seminorm.extendOfDominated` by any witness `x : F`. -/
theorem extendOfDominated_apply_le (j : F →ₗ[𝕜] G) (p : Seminorm 𝕜 F) (q : Seminorm 𝕜 G)
    (hpq : p ≤ q.comp j) (y : G) (x : F) :
    p.extendOfDominated j q hpq y ≤ p x + q (y - j x) :=
  csInf_le (bddBelow_infConvRange j p q y) ⟨x, rfl⟩

/-- The infimal-convolution extension is dominated by `q`. -/
theorem extendOfDominated_le (j : F →ₗ[𝕜] G) (p : Seminorm 𝕜 F) (q : Seminorm 𝕜 G)
    (hpq : p ≤ q.comp j) : p.extendOfDominated j q hpq ≤ q := fun y ↦ by
  simpa using extendOfDominated_apply_le j p q hpq y 0

/-- Lower bound on `Seminorm.extendOfDominated` from a uniform lower bound on
`p x + q (y - j x)`. -/
theorem le_extendOfDominated (j : F →ₗ[𝕜] G) (p : Seminorm 𝕜 F) (q : Seminorm 𝕜 G)
    (hpq : p ≤ q.comp j) {y : G} {C : ℝ} (hC : ∀ x : F, C ≤ p x + q (y - j x)) :
    C ≤ p.extendOfDominated j q hpq y := by
  refine le_csInf (nonempty_infConvRange j p q y) ?_
  rintro _ ⟨x, rfl⟩
  exact hC x

/-- The infimal-convolution extension agrees with `p` on the image of `j`. -/
@[simp, grind =]
theorem extendOfDominated_apply_map (j : F →ₗ[𝕜] G) (p : Seminorm 𝕜 F) (q : Seminorm 𝕜 G)
    (hpq : p ≤ q.comp j) (x : F) :
    p.extendOfDominated j q hpq (j x) = p x := by
  refine le_antisymm ?_ (le_extendOfDominated j p q hpq fun z ↦ ?_)
  · simpa using extendOfDominated_apply_le j p q hpq (j x) x
  · calc p x = p (z + (x - z)) := by rw [add_sub_cancel]
      _ ≤ p z + p (x - z) := map_add_le_add p z (x - z)
      _ ≤ p z + q (j (x - z)) := by gcongr; exact hpq (x - z)
      _ = p z + q (j x - j z) := by rw [map_sub]

/-- Composing `Seminorm.extendOfDominated` with `j` recovers `p`. -/
@[simp, grind =]
theorem extendOfDominated_comp (j : F →ₗ[𝕜] G) (p : Seminorm 𝕜 F) (q : Seminorm 𝕜 G)
    (hpq : p ≤ q.comp j) :
    (p.extendOfDominated j q hpq).comp j = p := by
  ext x
  exact extendOfDominated_apply_map j p q hpq x

/-- If the dominating seminorm `q` is continuous on a topological additive group `G`, then the
infimal-convolution extension `p.extendOfDominated j q hpq` is continuous on `G`. -/
theorem continuous_extendOfDominated [TopologicalSpace G] [IsTopologicalAddGroup G]
    (j : F →ₗ[𝕜] G) (p : Seminorm 𝕜 F) (q : Seminorm 𝕜 G)
    (hpq : p ≤ q.comp j) (hq : Continuous q) : Continuous (p.extendOfDominated j q hpq) := by
  rw [Metric.continuous_iff']
  intro y ε hε
  have hnhds : {y' : G | q (y' - y) < ε} ∈ 𝓝 y := by
    have hcont : Continuous (fun y' : G ↦ q (y' - y)) := hq.comp (continuous_sub_right y)
    exact (isOpen_lt hcont continuous_const).mem_nhds (by simpa [sub_self] using hε)
  filter_upwards [hnhds] with y' hy'
  rw [Real.dist_eq]
  have hle : |p.extendOfDominated j q hpq y' - p.extendOfDominated j q hpq y| ≤
      p.extendOfDominated j q hpq (y' - y) :=
    abs_sub_map_le_sub (p.extendOfDominated j q hpq) y' y
  exact hle.trans_lt ((extendOfDominated_le j p q hpq (y' - y)).trans_lt hy')

end InfimalConvolution

section InducingExtension

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [Module ℝ G] [IsScalarTower ℝ 𝕜 G]
  [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G] [LocallyConvexSpace ℝ G]

/-- Along any topologically inducing continuous linear map `j : F →L[𝕜] G` into a locally convex
space `G`, every continuous seminorm `p` on `F` is dominated by `q ∘ j` for some continuous
seminorm `q` on `G`. -/
theorem exists_continuous_le_comp_of_isInducing (j : F →L[𝕜] G) (hj : IsInducing j)
    {p : Seminorm 𝕜 F} (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 G, Continuous q ∧ p ≤ q.comp j.toLinearMap := by
  have : ContinuousSMul ℝ G := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 G := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  have : PolynormableSpace 𝕜 G := LocallyConvexSpace.toPolynormableSpace
  exact Seminorm.exists_le_comp_of_isInducing (f := j.toLinearMap) hp hj

/-- Every continuous seminorm on `F` extends to a continuous seminorm on a locally convex space `G`
along any topologically inducing continuous linear map `j : F →L[𝕜] G`. -/
theorem exists_continuous_extension_of_isInducing (j : F →L[𝕜] G) (hj : IsInducing j)
    {p : Seminorm 𝕜 F} (hp : Continuous p) :
    ∃ pExt : Seminorm 𝕜 G, Continuous pExt ∧ pExt.comp j.toLinearMap = p := by
  obtain ⟨q, hq_cont, hpq⟩ := exists_continuous_le_comp_of_isInducing j hj hp
  exact ⟨p.extendOfDominated j.toLinearMap q hpq,
    continuous_extendOfDominated j.toLinearMap p q hpq hq_cont,
    extendOfDominated_comp j.toLinearMap p q hpq⟩

/-- **Continuous seminorm extension with point separation**: along a topologically inducing
continuous linear map `j : F →L[𝕜] G` into a locally convex space `G`, any continuous seminorm `p`
on `F` extends to a continuous seminorm `pExt` on `G` taking value at least `C` at a prescribed
point `y₀ ∉ closure (Set.range j)`. -/
theorem exists_continuous_extension_ge_of_not_mem_closure (j : F →L[𝕜] G) (hj : IsInducing j)
    {p : Seminorm 𝕜 F} (hp : Continuous p) {y₀ : G} (hy₀ : y₀ ∉ closure (range j)) (C : ℝ) :
    ∃ pExt : Seminorm 𝕜 G, Continuous pExt ∧ pExt.comp j.toLinearMap = p ∧ C ≤ pExt y₀ := by
  have : ContinuousSMul ℝ G := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 G := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  have : PolynormableSpace 𝕜 G := LocallyConvexSpace.toPolynormableSpace
  obtain ⟨q, hq_cont, hpq⟩ := exists_continuous_le_comp_of_isInducing j hj hp
  have hcompl_nhds : (closure (range j))ᶜ ∈ 𝓝 y₀ :=
    isClosed_closure.isOpen_compl.mem_nhds hy₀
  have hshift_nhds : (fun z : G ↦ y₀ + z) ⁻¹' (closure (range j))ᶜ ∈ 𝓝 (0 : G) :=
    (continuous_const_add y₀).continuousAt.preimage_mem_nhds (by simpa using hcompl_nhds)
  obtain ⟨r, hr_cont, hr_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 G).mem_iff.mp hshift_nhds
  have hr_ge : ∀ x : F, 1 ≤ r (y₀ - j x) := fun x ↦ by
    by_contra! hlt
    have hmem : -(y₀ - j x) ∈ r.ball 0 1 := by
      rw [r.mem_ball_zero, map_neg_eq_map]
      exact hlt
    have hnot : y₀ + -(y₀ - j x) ∉ closure (range j) := hr_sub hmem
    rw [show y₀ + -(y₀ - j x) = j x by abel] at hnot
    exact hnot (subset_closure ⟨x, rfl⟩)
  let M : ℝ≥0 := (max C 0).toNNReal
  let q' : Seminorm 𝕜 G := q + M • r
  have hq'_cont : Continuous q' := hq_cont.add (hr_cont.const_smul _)
  have hpq' : p ≤ q'.comp j.toLinearMap := fun x ↦ by
    have h1 : p x ≤ q (j x) := hpq x
    have h2 : (0 : ℝ) ≤ (M : ℝ) * r (j x) := mul_nonneg M.coe_nonneg (apply_nonneg r _)
    change p x ≤ q (j x) + (M : ℝ) * r (j x)
    linarith
  refine ⟨p.extendOfDominated j.toLinearMap q' hpq',
    continuous_extendOfDominated j.toLinearMap p q' hpq' hq'_cont,
    extendOfDominated_comp j.toLinearMap p q' hpq',
    le_extendOfDominated j.toLinearMap p q' hpq' fun x ↦ ?_⟩
  have hM_ge : C ≤ (M : ℝ) := by
    rw [Real.coe_toNNReal _ (le_max_right C 0)]
    exact le_max_left C 0
  have hMr_ge : (M : ℝ) ≤ (M : ℝ) * r (y₀ - j x) :=
    le_mul_of_one_le_right M.coe_nonneg (hr_ge x)
  have hpx : 0 ≤ p x := apply_nonneg p x
  have hqx : 0 ≤ q (y₀ - j x) := apply_nonneg q _
  change C ≤ p x + (q (y₀ - j x) + (M : ℝ) * r (y₀ - j x))
  linarith

end InducingExtension

end Seminorm

namespace LocallyConvex

/-- A topological linear embedding from a complete uniform additive group into a Hausdorff
topological additive group is a closed embedding. -/
theorem isClosedEmbedding_of_isEmbedding_of_completeSpace {𝕜 F G : Type*} [Semiring 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    (j : F →L[𝕜] G) (hj : IsEmbedding j) : IsClosedEmbedding j := by
  let _ : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  have hunif : IsUniformInducing j :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := j.toLinearMap.toAddMonoidHom) hj.isInducing
  have hcomp : IsComplete (range j) := by
    simpa only [image_univ] using (isComplete_image_iff hunif).mpr isComplete_univ
  exact ⟨hj, hcomp.isClosed⟩

end LocallyConvex

namespace Bornology.IsVonNBounded

/-- Von Neumann boundedness reflects along any topologically inducing continuous linear map. -/
theorem of_isInducing_image {𝕜 F G : Type*} [NormedField 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    (j : F →L[𝕜] G) (hj : IsInducing j) {S : Set F} (hS : IsVonNBounded 𝕜 (j '' S)) :
    IsVonNBounded 𝕜 S :=
  hj.isVonNBounded (f := j.toLinearMap) hS

/-- If `j : F →L[𝕜] G` is topologically inducing and `B ⊆ G` is von Neumann bounded, then its
preimage `j ⁻¹' B` is von Neumann bounded in `F`. -/
theorem preimage_of_isInducing {𝕜 F G : Type*} [NormedField 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    (j : F →L[𝕜] G) (hj : IsInducing j) {B : Set G} (hB : IsVonNBounded 𝕜 B) :
    IsVonNBounded 𝕜 (j ⁻¹' B) :=
  of_isInducing_image j hj <| hB.subset (image_preimage_subset j B)

end Bornology.IsVonNBounded
