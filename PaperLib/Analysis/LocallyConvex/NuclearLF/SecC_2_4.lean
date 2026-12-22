/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.TensorProduct
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_4.Approximation
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_4.Permanence

import PaperLib.Analysis.LocallyConvex.NuclearFactorization
import Mathlib.Analysis.LocallyConvex.AbsConvex
import TauCeti.Analysis.LocallyConvex.Barrelled

/-!
# Nuclear Fréchet Reflexivity, Nuclear Series Representations, and the Schwartz Kernel Theorem

This module assembles the principal duality and kernel theorems for nuclear spaces and Schwartz
spaces over `[RCLike 𝕜]`.

## Main declarations

1. **Nuclear Fréchet reflexivity**:
   - `IsNuclearSpace.doubleDualCLE`: every nuclear Fréchet space `E` is
     canonically topologically isomorphic to its strong bidual `StrongDual 𝕜 (StrongDual 𝕜 E)`.
   - `SchwartzMap.doubleDualCLE`: reflexivity `𝓢(ℝ^d, ℂ) ≃L[ℂ] 𝓢''(ℝ^d, ℂ)`.
2. **Continuous bilinear functionals on completed projective tensor products and nuclear series
   representations**:
   - `LocallyConvex.CompletedProjectiveTensor.exists_strongDual_iff`,
     `LocallyConvex.CompletedProjectiveTensor.exists_strongDual_iff_continuous`: characterization of
     continuous bilinear forms on `E × F` that extend continuously to
     `CompletedProjectiveTensor 𝕜 E F`.
   - `IsNuclearSpace.bilinear_series_representation_iff`,
     `IsNuclearSpace.operator_series_representation_iff`,
     `IsNuclearSpace.exists_hasSum_operator_series`: every continuous bilinear functional or
     operator `E →L[𝕜] StrongDual 𝕜 F` with a nuclear domain admits an `ℓ¹`-weighted series
     representation over equicontinuous sequences in `StrongDual 𝕜 E` and `StrongDual 𝕜 F`
     (converging unconditionally in `𝕜`, `StrongDual 𝕜 F`, and `E →L[𝕜] StrongDual 𝕜 F`).
3. **Strong-dual tensor–operator isomorphism and Nuclear Fréchet Kernel Theorem**:
   - `IsNuclearSpace.strongDualCompletedProjectiveTensorCLE`:
     `(StrongDual 𝕜 E) ⊗̂_π F ≃L[𝕜] (E →L[𝕜] F)` when `E` is nuclear Fréchet and `F` is complete
     Hausdorff polynormable.
   - `IsNuclearSpace.clmStrongDualEquivStrongDualCompletedProjectiveTensor`:
     `(E →L[𝕜] StrongDual 𝕜 F) ≃L[𝕜] StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F)` when `E`
     is nuclear Fréchet and `F` is Fréchet.
   - `LocallyConvex.CompletedProjectiveTensor.strongDualTensorStrongDualCLE`:
     `(StrongDual 𝕜 E) ⊗̂_π (StrongDual 𝕜 F) ≃L[𝕜] StrongDual 𝕜 (E ⊗̂_π F)`.
4. **Schwartz Kernel Theorem and Hermite-basis evaluation**:
   - `SchwartzMap.strongDualCompletedProjectiveTensorEquivCLM`,
     `SchwartzMap.strongDualTensorStrongDualCLE`,
     `SchwartzMap.kernelTheoremCLE`: canonical topological linear isomorphisms
     `𝓢'(ℝ^m, ℂ) ⊗̂_π 𝓢(ℝ^n, ℂ) ≃L[ℂ] (𝓢(ℝ^m, ℂ) →L[ℂ] 𝓢(ℝ^n, ℂ))`,
     `𝓢'(ℝ^m, ℂ) ⊗̂_π 𝓢'(ℝ^n, ℂ) ≃L[ℂ] 𝓢'(ℝ^{m + n}, ℂ)`, and
     `(𝓢(ℝ^m, ℂ) →L[ℂ] 𝓢'(ℝ^n, ℂ)) ≃L[ℂ] 𝓢'(ℝ^{m + n}, ℂ)`.
   - `SchwartzMap.kernelTheorem_hermite_witness`: concrete evaluation on
     multidimensional Hermite functions and Hermite coefficient functionals.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped BigOperators ComplexOrder NNReal Pointwise SchwartzMap TensorProduct
  UniformConvergence

/-! ### 1. Nuclear Fréchet reflexivity -/

section NuclearFrechetReflexivity

/-- Every nuclear Fréchet space `E` over `[RCLike 𝕜]` is canonically topologically isomorphic to
its strong bidual `StrongDual 𝕜 (StrongDual 𝕜 E)`. -/
noncomputable def IsNuclearSpace.doubleDualCLE
    (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [hF : IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E] :
    E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  let _ : IsUniformAddGroup E := hF.isUniformAddGroup
  let _ : T2Space E := hF.t2Space
  let _ : CompleteSpace E := hF.completeSpace
  let _ : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : LocallyConvexSpace ℝ E := IsFrechetSpace.locallyConvexSpace (𝕜 := 𝕜) (E := E)
  let _ : BarrelledSpace 𝕜 E := IsFrechetSpace.barrelledSpace
  let _ : MontelSpace 𝕜 E := IsNuclearSpace.toMontelSpace
  MontelSpace.doubleDualCLE 𝕜 E

@[simp, grind =]
theorem IsNuclearSpace.doubleDualCLE_apply
    (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [hF : IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E] (x : E) (φ : StrongDual 𝕜 E) :
    IsNuclearSpace.doubleDualCLE 𝕜 E x φ = φ x := by
  let _ : IsUniformAddGroup E := hF.isUniformAddGroup
  let _ : T2Space E := hF.t2Space
  let _ : CompleteSpace E := hF.completeSpace
  let _ : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : LocallyConvexSpace ℝ E := IsFrechetSpace.locallyConvexSpace (𝕜 := 𝕜) (E := E)
  let _ : BarrelledSpace 𝕜 E := IsFrechetSpace.barrelledSpace
  let _ : MontelSpace 𝕜 E := IsNuclearSpace.toMontelSpace
  exact MontelSpace.doubleDualCLE_apply 𝕜 E x φ

@[simp, grind =]
theorem IsNuclearSpace.apply_doubleDualCLE_symm
    (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
    (Ψ : StrongDual 𝕜 (StrongDual 𝕜 E)) (φ : StrongDual 𝕜 E) :
    φ ((IsNuclearSpace.doubleDualCLE 𝕜 E).symm Ψ) = Ψ φ := by
  simpa only [← IsNuclearSpace.doubleDualCLE_apply 𝕜 E _ φ] using
    congrArg (fun Λ : StrongDual 𝕜 (StrongDual 𝕜 E) ↦ Λ φ)
      ((IsNuclearSpace.doubleDualCLE 𝕜 E).apply_symm_apply Ψ)

/-- Reflexivity of Schwartz space: `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` is canonically topologically
isomorphic to its strong bidual `StrongDual ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ))`. -/
noncomputable def SchwartzMap.doubleDualCLE (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) ≃L[ℂ]
      StrongDual ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :=
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.isNuclearSpace d
  IsNuclearSpace.doubleDualCLE ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)

@[simp, grind =]
theorem SchwartzMap.doubleDualCLE_apply (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (φ : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    SchwartzMap.doubleDualCLE d f φ = φ f := by
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.isNuclearSpace d
  exact IsNuclearSpace.doubleDualCLE_apply ℂ _ f φ

@[simp, grind =]
theorem SchwartzMap.apply_doubleDualCLE_symm (d : ℕ)
    (Ψ : StrongDual ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)))
    (φ : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    φ ((SchwartzMap.doubleDualCLE d).symm Ψ) = Ψ φ := by
  simpa only [← SchwartzMap.doubleDualCLE_apply d _ φ] using
    congrArg (fun Λ : StrongDual ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ↦ Λ φ)
      ((SchwartzMap.doubleDualCLE d).apply_symm_apply Ψ)

end NuclearFrechetReflexivity

/-! ### 2. Continuous bilinear forms and nuclear series representations -/

section BilinearAndSeriesRepresentations

section PrivateBilinearHelpers

private lemma bilinear_bound_of_lt_one {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (h : ∀ x y, p x < 1 → q y < 1 → ‖B x y‖ < 1) (x : E) (y : F) :
    ‖B x y‖ ≤ p x * q y := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let δ : ℝ := min 1 (η / (p x + q y + 1))
  have hp0 : 0 ≤ p x := apply_nonneg p x
  have hq0 : 0 ≤ q y := apply_nonneg q y
  have hden : 0 < p x + q y + 1 := by linarith
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hη hden)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_div : δ ≤ η / (p x + q y + 1) := min_le_right _ _
  let c₁ : ℝ := p x + δ
  let c₂ : ℝ := q y + δ
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₂_pos : 0 < c₂ := by linarith
  have hpx : p (((c₁ : 𝕜)⁻¹) • x) < 1 := by
    rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc₁_pos,
      inv_mul_lt_iff₀ hc₁_pos, mul_one]
    linarith
  have hqy : q (((c₂ : 𝕜)⁻¹) • y) < 1 := by
    rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc₂_pos,
      inv_mul_lt_iff₀ hc₂_pos, mul_one]
    linarith
  have hunit := h (((c₁ : 𝕜)⁻¹) • x) (((c₂ : 𝕜)⁻¹) • y) hpx hqy
  have hval : B (((c₁ : 𝕜)⁻¹) • x) (((c₂ : 𝕜)⁻¹) • y) =
      ((c₁ : 𝕜)⁻¹ * (c₂ : 𝕜)⁻¹) * B x y := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hval, norm_mul, norm_mul, norm_inv, norm_inv, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_pos hc₁_pos, abs_of_pos hc₂_pos] at hunit
  have hmul_le : ‖B x y‖ ≤ c₁ * c₂ := by
    have hunit' : (c₁ * c₂)⁻¹ * ‖B x y‖ < 1 := by
      rwa [mul_inv]
    exact ((inv_mul_lt_iff₀ (mul_pos hc₁_pos hc₂_pos)).1 hunit').le.trans_eq (mul_one _)
  have hrem : δ * (p x + q y + δ) ≤ η := by
    calc
      δ * (p x + q y + δ) ≤ δ * (p x + q y + 1) := by gcongr
      _ ≤ (η / (p x + q y + 1)) * (p x + q y + 1) := by gcongr
      _ = η := div_mul_cancel₀ η hden.ne'
  calc
    ‖B x y‖ ≤ (p x + δ) * (q y + δ) := hmul_le
    _ = p x * q y + δ * (p x + q y + δ) := by ring
    _ ≤ p x * q y + η := by linarith

private lemma exists_seminorm_prod_bound_of_continuous_bilinear {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} (hB : Continuous fun z : E × F ↦ B z.1 z.2) :
    ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F),
      Continuous p ∧ Continuous q ∧ ∀ x y, ‖B x y‖ ≤ p x * q y := by
  have hmem : (fun z : E × F ↦ B z.1 z.2) ⁻¹' Metric.ball 0 1 ∈ 𝓝 ((0 : E), (0 : F)) :=
    hB.continuousAt (by simpa using Metric.ball_mem_nhds (0 : 𝕜) one_pos)
  rw [nhds_prod_eq] at hmem
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, hsub⟩ :=
    ((PolynormableSpace.hasBasis_zero_ball 𝕜 E).prod
      (PolynormableSpace.hasBasis_zero_ball 𝕜 F)).mem_iff.1 hmem
  dsimp only at hp hq hsub
  refine ⟨p, q, hp, hq, bilinear_bound_of_lt_one fun x y hx hy ↦ ?_⟩
  have hball := hsub
    (Set.mk_mem_prod ((Seminorm.mem_ball_zero p).2 hx) ((Seminorm.mem_ball_zero q).2 hy))
  simpa [Metric.mem_ball, dist_zero_right] using hball

private lemma continuous_bilinear_of_seminorm_prod_bound {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSub E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSub F]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} {C : ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hB : ∀ x y, ‖B x y‖ ≤ C * p x * q y) :
    Continuous fun z : E × F ↦ B z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hp1 : Continuous fun z : E × F ↦ p (z.1 - x₀) :=
    hp.comp (continuous_fst.sub continuous_const)
  have hq1 : Continuous fun z : E × F ↦ q (z.2 - y₀) :=
    hq.comp (continuous_snd.sub continuous_const)
  have hcont : Continuous fun z : E × F ↦
      C * p (z.1 - x₀) * q (z.2 - y₀) + C * p (z.1 - x₀) * q y₀ +
        C * p x₀ * q (z.2 - y₀) :=
    (((continuous_const.mul hp1).mul hq1).add ((continuous_const.mul hp1).mul continuous_const)).add
      ((continuous_const.mul continuous_const).mul hq1)
  have hval :
      C * p (x₀ - x₀) * q (y₀ - y₀) + C * p (x₀ - x₀) * q y₀ + C * p x₀ * q (y₀ - y₀) = 0 := by
    simp
  filter_upwards [(hcont.tendsto (x₀, y₀)).eventually_lt_const (hval ▸ hε)] with z hz
  have hdiff : B z.1 z.2 - B x₀ y₀ =
      B (z.1 - x₀) (z.2 - y₀) + B (z.1 - x₀) y₀ + B x₀ (z.2 - y₀) := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  rw [dist_eq_norm, hdiff]
  have h1 := norm_add_le (B (z.1 - x₀) (z.2 - y₀) + B (z.1 - x₀) y₀) (B x₀ (z.2 - y₀))
  have h2 := norm_add_le (B (z.1 - x₀) (z.2 - y₀)) (B (z.1 - x₀) y₀)
  have h3 := hB (z.1 - x₀) (z.2 - y₀)
  have h4 := hB (z.1 - x₀) y₀
  have h5 := hB x₀ (z.2 - y₀)
  linarith

private noncomputable def liftBilinearToCompletedProjectiveTensorDual {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} {C : ℝ}
    (hp : Continuous p) (hq : Continuous q) (hC : 0 ≤ C)
    (hB : ∀ x y, ‖B x y‖ ≤ C * p x * q y) :
    StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
  let f₀ : LocallyConvex.ProjectiveTensor 𝕜 E F →ₗ[𝕜] 𝕜 :=
    (TensorProduct.lift B).comp (LocallyConvex.ProjectiveTensor.equiv 𝕜 E F).toLinearMap
  have hcont₀ : Continuous f₀ := by
    refine WithSeminorms.continuous_of_isBounded
      (LocallyConvex.ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F))
      (norm_withSeminorms 𝕜 𝕜) f₀ fun _ ↦ ?_
    refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, ⟨C, hC⟩, fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    change ‖TensorProduct.lift B u.toTensorProduct‖ ≤
      C * (p.projectiveTensor q) u.toTensorProduct
    exact Seminorm.apply_lift_le_mul_projectiveTensor p q (normSeminorm 𝕜 𝕜) B hB
      u.toTensorProduct
  (ContinuousLinearMap.mk f₀ hcont₀).fromCompletion

private theorem liftBilinearToCompletedProjectiveTensorDual_tmul {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} {C : ℝ}
    (hp : Continuous p) (hq : Continuous q) (hC : 0 ≤ C)
    (hB : ∀ x y, ‖B x y‖ ≤ C * p x * q y) (x : E) (y : F) :
    liftBilinearToCompletedProjectiveTensorDual B hp hq hC hB
      (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) = B x y := by
  simp [liftBilinearToCompletedProjectiveTensorDual,
    LocallyConvex.CompletedProjectiveTensor.tmul_apply]

private theorem isVonNBounded_image2_tmul {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {B₁ : Set E} (hB₁ : IsVonNBounded 𝕜 B₁) {B₂ : Set F} (hB₂ : IsVonNBounded 𝕜 B₂) :
    IsVonNBounded 𝕜
      (Set.image2 (fun x y ↦ LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) B₁ B₂) := by
  have hws :=
    (LocallyConvex.ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).completion
  rw [hws.isVonNBounded_iff_seminorm_bddAbove]
  rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  obtain ⟨M₁, hM₁⟩ := p.isBornivorous_of_continuous hp B₁ hB₁
  obtain ⟨M₂, hM₂⟩ := q.isBornivorous_of_continuous hq B₂ hB₂
  refine ⟨max 0 M₁ * max 0 M₂, ?_⟩
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  change LocallyConvex.CompletedProjectiveTensor.seminorm hp hq
    (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) ≤ max 0 M₁ * max 0 M₂
  refine (LocallyConvex.CompletedProjectiveTensor.seminorm_tmul_le hp hq x y).trans ?_
  have hx' : p x ≤ max 0 M₁ := (hM₁ (mem_image_of_mem p hx)).trans (le_max_right 0 M₁)
  have hy' : q y ≤ max 0 M₂ := (hM₂ (mem_image_of_mem q hy)).trans (le_max_right 0 M₂)
  exact mul_le_mul hx' hy' (apply_nonneg q y) (le_max_left 0 M₁)

end PrivateBilinearHelpers

namespace LocallyConvex

namespace CompletedProjectiveTensor

/-- A bilinear form `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` factors through a continuous linear functional on
`CompletedProjectiveTensor 𝕜 E F` if and only if `‖B x y‖ ≤ p x * q y` for some continuous
seminorms `p` on `E` and `q` on `F`. -/
theorem exists_strongDual_iff {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    (∃ Λ : StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F),
        ∀ x y, Λ (tmul 𝕜 E F x y) = B x y) ↔
      ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F),
        Continuous p ∧ Continuous q ∧ ∀ x y, ‖B x y‖ ≤ p x * q y := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    have hws := (ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).completion
    obtain ⟨s, C, -, hbound⟩ := Seminorm.bound_of_continuous hws
      ((normSeminorm 𝕜 𝕜).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
    let p₀ : Seminorm 𝕜 E := ∑ pq ∈ s, pq.1.val
    let q₀ : Seminorm 𝕜 F := ∑ pq ∈ s, pq.2.val
    have hp₀ : Continuous p₀ := Seminorm.continuous_finsetSum fun pq _ ↦ pq.1.property
    have hq₀ : Continuous q₀ := Seminorm.continuous_finsetSum fun pq _ ↦ pq.2.property
    refine ⟨C • p₀, q₀, hp₀.const_smul (C : ℝ), hq₀, fun x y ↦ ?_⟩
    rw [← hΛ x y]
    have hle := hbound (tmul 𝕜 E F x y)
    change ‖Λ (tmul 𝕜 E F x y)‖ ≤
      (C : ℝ) * (s.sup fun pq ↦ seminorm pq.1.property pq.2.property) (tmul 𝕜 E F x y) at hle
    have hsup : (s.sup fun pq ↦ seminorm pq.1.property pq.2.property) (tmul 𝕜 E F x y) ≤
        p₀ x * q₀ y := by
      refine Seminorm.finset_sup_apply_le (mul_nonneg (apply_nonneg p₀ x) (apply_nonneg q₀ y))
        fun pq hpq ↦ ?_
      rw [seminorm_tmul pq.1.property pq.2.property x y]
      have hx : pq.1.val x ≤ p₀ x := by
        change pq.1.val x ≤ (FunLike.coeAddMonoidHom _ _ _ p₀) x
        simp only [p₀, map_sum, Finset.sum_apply]
        exact Finset.single_le_sum (fun pq' _ ↦ apply_nonneg pq'.1.val x) hpq
      have hy : pq.2.val y ≤ q₀ y := by
        change pq.2.val y ≤ (FunLike.coeAddMonoidHom _ _ _ q₀) y
        simp only [q₀, map_sum, Finset.sum_apply]
        exact Finset.single_le_sum (fun pq' _ ↦ apply_nonneg pq'.2.val y) hpq
      exact mul_le_mul hx hy (apply_nonneg _ y) (apply_nonneg p₀ x)
    calc
      ‖Λ (tmul 𝕜 E F x y)‖ ≤ (C : ℝ) * (p₀ x * q₀ y) :=
        hle.trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)
      _ = (C • p₀) x * q₀ y := by simp [NNReal.smul_def, smul_eq_mul, mul_assoc]
  · rintro ⟨p, q, hp, hq, hB⟩
    refine ⟨liftBilinearToCompletedProjectiveTensorDual B hp hq zero_le_one
      (fun x y ↦ by simpa only [one_mul] using hB x y), fun x y ↦ ?_⟩
    exact liftBilinearToCompletedProjectiveTensorDual_tmul B hp hq zero_le_one _ x y

/-- Over polynormable spaces with continuous subtraction, a bilinear form `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`
extends to `StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F)` if and only if `B` is jointly
continuous on `E × F`. -/
theorem exists_strongDual_iff_continuous {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSub E] [PolynormableSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSub F] [PolynormableSpace 𝕜 F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    (∃ Λ : StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F),
        ∀ x y, Λ (tmul 𝕜 E F x y) = B x y) ↔
      Continuous fun z : E × F ↦ B z.1 z.2 := by
  rw [exists_strongDual_iff]
  constructor
  · rintro ⟨p, q, hp, hq, hB⟩
    exact continuous_bilinear_of_seminorm_prod_bound (C := 1) hp hq
      fun x y ↦ by simpa only [one_mul] using hB x y
  · exact exists_seminorm_prod_bound_of_continuous_bilinear

end CompletedProjectiveTensor

end LocallyConvex

section NuclearSeriesTheorem

/-- **Nuclear bilinear series representation**: when `E` is nuclear over `[RCLike 𝕜]`, a
bilinear form `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` extends to a continuous linear functional on
`CompletedProjectiveTensor 𝕜 E F` if and only if `B x y = ∑' m, a m * φ m x * ψ m y` for an
`ℓ¹` scalar sequence `a` and equicontinuous sequences `(φ m)` in `StrongDual 𝕜 E` and `(ψ m)` in
`StrongDual 𝕜 F`. -/
theorem IsNuclearSpace.bilinear_series_representation_iff
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [hE : IsNuclearSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    (∃ Λ : StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F),
        ∀ x y, Λ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) = B x y) ↔
      ∃ (a : ℕ → 𝕜) (φ : ℕ → StrongDual 𝕜 E) (ψ : ℕ → StrongDual 𝕜 F),
        Summable (fun m ↦ ‖a m‖) ∧
          (∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ m x, ‖φ m x‖ ≤ p x) ∧
          (∃ q : Seminorm 𝕜 F, Continuous q ∧ ∀ m y, ‖ψ m y‖ ≤ q y) ∧
          ∀ x y, HasSum (fun m ↦ a m * φ m x * ψ m y) (B x y) := by
  constructor
  · intro hΛ
    obtain ⟨p, q, hp, hq, hB⟩ :=
      (LocallyConvex.CompletedProjectiveTensor.exists_strongDual_iff B).1 hΛ
    obtain ⟨p', hp', hpp', hnuc⟩ := hE.exists_le_mem_nuclearOperators p hp
    obtain ⟨a, u, w, ha_sum, hu_norm, hw_norm, hJ_sum⟩ :=
      TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum.1 hnuc
    let B_right (x : E) : StrongDual 𝕜 q.LocalCompletion :=
      q.localCompletionLift (B x) (p x) (hB x)
    let B_right_lin : E →ₗ[𝕜] StrongDual 𝕜 q.LocalCompletion :=
      { toFun := B_right
        map_add' := fun x₁ x₂ ↦ by
          ext v
          induction v using q.localCompletionInduction with
          | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
          | ih y =>
            simp only [B_right, Seminorm.localCompletionLift_apply_toLocalCompletion,
              add_apply, map_add, LinearMap.add_apply]
        map_smul' := fun c x ↦ by
          ext v
          induction v using q.localCompletionInduction with
          | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
          | ih y =>
            simp only [B_right, Seminorm.localCompletionLift_apply_toLocalCompletion,
              smul_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
    have hB_right_norm : ∀ x : E, ‖B_right_lin x‖ ≤ 1 * p x := fun x ↦ by
      rw [one_mul]
      exact q.norm_localCompletionLift_le (B x) (p x) (apply_nonneg p x) (hB x)
    let Btilde : p.LocalCompletion →L[𝕜] StrongDual 𝕜 q.LocalCompletion :=
      p.localCompletionLift B_right_lin 1 hB_right_norm
    have hBtilde_norm : ‖Btilde‖ ≤ 1 :=
      p.norm_localCompletionLift_le B_right_lin 1 zero_le_one hB_right_norm
    let toP' : E →L[𝕜] p'.LocalCompletion :=
      ⟨p'.toLocalCompletion, Seminorm.continuous_toLocalCompletion hp'⟩
    let toQ : F →L[𝕜] q.LocalCompletion :=
      ⟨q.toLocalCompletion, Seminorm.continuous_toLocalCompletion hq⟩
    let φ : ℕ → StrongDual 𝕜 E := fun m ↦ (u m).comp toP'
    let ψ : ℕ → StrongDual 𝕜 F := fun m ↦ (Btilde (w m)).comp toQ
    refine ⟨a, φ, ψ, ha_sum, ⟨p', hp', fun m x ↦ ?_⟩, ⟨q, hq, fun m y ↦ ?_⟩, fun x y ↦ ?_⟩
    · change ‖u m (p'.toLocalCompletion x)‖ ≤ p' x
      calc
        ‖u m (p'.toLocalCompletion x)‖ ≤ ‖u m‖ * ‖p'.toLocalCompletion x‖ := (u m).le_opNorm _
        _ ≤ 1 * p' x := by
          rw [p'.norm_toLocalCompletion]
          exact mul_le_mul_of_nonneg_right (hu_norm m) (apply_nonneg p' x)
        _ = p' x := one_mul _
    · change ‖Btilde (w m) (q.toLocalCompletion y)‖ ≤ q y
      calc
        ‖Btilde (w m) (q.toLocalCompletion y)‖
            ≤ ‖Btilde (w m)‖ * ‖q.toLocalCompletion y‖ := (Btilde (w m)).le_opNorm _
        _ ≤ (‖Btilde‖ * ‖w m‖) * q y := by
          rw [q.norm_toLocalCompletion]
          exact mul_le_mul_of_nonneg_right (Btilde.le_opNorm _) (apply_nonneg q y)
        _ ≤ (1 * 1) * q y :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hBtilde_norm (hw_norm m) (norm_nonneg _) zero_le_one)
            (apply_nonneg q y)
        _ = q y := by ring
    · let evalY : p.LocalCompletion →L[𝕜] 𝕜 :=
        (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) (q.toLocalCompletion y)).comp Btilde
      have hJ_x : HasSum (fun m ↦ a m • u m (p'.toLocalCompletion x) • w m)
          (p.toLocalCompletion x) := by
        simpa only [Seminorm.localLinkingOfLe_apply_toLocalCompletion] using
          hJ_sum (p'.toLocalCompletion x)
      have heval_x : evalY (p.toLocalCompletion x) = B x y := by
        simp only [evalY, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.applyₗ_apply_apply,
          Btilde, Seminorm.localCompletionLift_apply_toLocalCompletion]
        change B_right x (q.toLocalCompletion y) = B x y
        simp [B_right]
      rw [← heval_x]
      exact (evalY.hasSum hJ_x).congr_fun fun m ↦ by
        simp only [evalY, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.applyₗ_apply_apply,
          map_smul, smul_eq_mul, mul_assoc, φ, ψ, toP', toQ, ContinuousLinearMap.coe_mk']
  · rintro ⟨a, φ, ψ, ha_sum, ⟨p, hp, hφ⟩, ⟨q, hq, hψ⟩, hsum⟩
    let C : ℝ := ∑' m, ‖a m‖
    have hC : 0 ≤ C := tsum_nonneg fun _ ↦ norm_nonneg _
    have hB_le : ∀ x y, ‖B x y‖ ≤ C * p x * q y := fun x y ↦ by
      have hterm_le : ∀ m, ‖a m * φ m x * ψ m y‖ ≤ ‖a m‖ * (p x * q y) := fun m ↦ by
        rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hφ m x) (hψ m y) (norm_nonneg _) (apply_nonneg p x)) (norm_nonneg _)
      have hsumm : Summable fun m ↦ ‖a m * φ m x * ψ m y‖ :=
        (ha_sum.mul_right (p x * q y)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      calc
        ‖B x y‖ = ‖∑' m, a m * φ m x * ψ m y‖ := by rw [(hsum x y).tsum_eq]
        _ ≤ ∑' m, ‖a m * φ m x * ψ m y‖ := norm_tsum_le_tsum_norm hsumm
        _ ≤ ∑' m, ‖a m‖ * (p x * q y) :=
          hsumm.tsum_le_tsum hterm_le (ha_sum.mul_right (p x * q y))
        _ = C * p x * q y := by rw [tsum_mul_right, mul_assoc]
    exact ⟨liftBilinearToCompletedProjectiveTensorDual B hp hq hC hB_le, fun x y ↦
      liftBilinearToCompletedProjectiveTensorDual_tmul B hp hq hC hB_le x y⟩

private theorem hasSum_smulRight_of_bilinear_hasSum {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {T : E →L[𝕜] StrongDual 𝕜 F} {a : ℕ → 𝕜} {φ : ℕ → StrongDual 𝕜 E}
    {ψ : ℕ → StrongDual 𝕜 F} {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (ha_sum : Summable fun m ↦ ‖a m‖) (hp : Continuous p) (hq : Continuous q)
    (hφ : ∀ m x, ‖φ m x‖ ≤ p x) (hψ : ∀ m y, ‖ψ m y‖ ≤ q y)
    (hsum : ∀ x y, HasSum (fun m ↦ a m * φ m x * ψ m y) (T x y)) :
    HasSum (fun m ↦ a m • (φ m).smulRight (ψ m)) T ∧
      ∀ x, HasSum (fun m ↦ (a m * φ m x) • ψ m) (T x) := by
  have htail : ∀ (M : ℝ) (s : Finset ℕ) (x : E) (y : F),
      p x * q y ≤ M → 0 ≤ M →
      ‖∑ m ∈ s, a m * φ m x * ψ m y - T x y‖ ≤ M * (∑' m, ‖a m‖ - ∑ m ∈ s, ‖a m‖) := by
    intro M s x y hM hM0
    let g : ℕ → 𝕜 := fun m ↦ a m * φ m x * ψ m y
    have hdiff_tendsto : Tendsto (fun t : Finset ℕ ↦ ‖∑ m ∈ t, g m - ∑ m ∈ s, g m‖)
        atTop (𝓝 ‖T x y - ∑ m ∈ s, g m‖) :=
      tendsto_norm.comp (Filter.Tendsto.sub (hsum x y) tendsto_const_nhds)
    have hfin_bound : ∀ᶠ t : Finset ℕ in atTop,
        ‖∑ m ∈ t, g m - ∑ m ∈ s, g m‖ ≤ M * (∑' m, ‖a m‖ - ∑ m ∈ s, ‖a m‖) := by
      filter_upwards [Filter.eventually_atTop.2 ⟨s, fun t hst ↦ hst⟩] with t hst
      rw [← Finset.sum_sdiff_eq_sub hst]
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ m ∈ t \ s, ‖g m‖ ≤ ∑ m ∈ t \ s, M * ‖a m‖ := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          change ‖a m * φ m x * ψ m y‖ ≤ M * ‖a m‖
          rw [norm_mul, norm_mul, mul_assoc, mul_comm M ‖a m‖]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul (hφ m x) (hψ m y) (norm_nonneg _) (apply_nonneg p x)).trans hM)
            (norm_nonneg _)
        _ = M * ∑ m ∈ t \ s, ‖a m‖ := (Finset.mul_sum _ _ _).symm
        _ = M * (∑ m ∈ t, ‖a m‖ - ∑ m ∈ s, ‖a m‖) := by rw [Finset.sum_sdiff_eq_sub hst]
        _ ≤ M * (∑' m, ‖a m‖ - ∑ m ∈ s, ‖a m‖) := by
          gcongr
          exact ha_sum.sum_le_tsum t fun _ _ ↦ norm_nonneg _
    rw [norm_sub_rev]
    exact le_of_tendsto hdiff_tendsto hfin_bound
  have h1 : HasSum (fun m ↦ a m • (φ m).smulRight (ψ m)) T := by
    have hws_op := ContinuousLinearMap.withSeminorms_boundedSupSeminorm 𝕜 E (StrongDual 𝕜 F)
      (StrongDual.withSeminorms_boundedSupSeminorm 𝕜 F)
    rw [HasSum, hws_op.tendsto_nhds]
    rintro ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩⟩ ε hε
    obtain ⟨M₁, hM₁⟩ := p.isBornivorous_of_continuous hp B₁ hB₁
    obtain ⟨M₂, hM₂⟩ := q.isBornivorous_of_continuous hq B₂ hB₂
    let M : ℝ := max 0 M₁ * max 0 M₂ + 1
    have hM_pos : 0 < M := by positivity
    have htend : Tendsto (fun s : Finset ℕ ↦ ∑ m ∈ s, ‖a m‖) atTop (𝓝 (∑' m, ‖a m‖)) :=
      ha_sum.hasSum
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1
      ((Metric.tendsto_nhds.1 htend) (ε / M) (div_pos hε hM_pos))
    refine Filter.eventually_atTop.2 ⟨s₀, fun s hs ↦ ?_⟩
    have htail_lt : ∑' m, ‖a m‖ - ∑ m ∈ s, ‖a m‖ < ε / M := by
      have hs' := hs₀ s₀ le_rfl
      rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (ha_sum.sum_le_tsum s₀ fun _ _ ↦ norm_nonneg _))] at hs'
      have hle : ∑ m ∈ s₀, ‖a m‖ ≤ ∑ m ∈ s, ‖a m‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ norm_nonneg _
      linarith
    have hsub_le : ContinuousLinearMap.boundedSupSeminorm 𝕜 E (StrongDual 𝕜 F) hB₁
        (StrongDual.continuous_boundedSupSeminorm 𝕜 F hB₂)
        ((∑ m ∈ s, a m • (φ m).smulRight (ψ m)) - T) ≤
        M * (∑' m, ‖a m‖ - ∑ m ∈ s, ‖a m‖) := by
      refine (ContinuousLinearMap.boundedSupSeminorm_le_iff 𝕜 E (StrongDual 𝕜 F) hB₁
        (StrongDual.continuous_boundedSupSeminorm 𝕜 F hB₂)
        (mul_nonneg hM_pos.le (sub_nonneg.2 (ha_sum.sum_le_tsum s fun _ _ ↦ norm_nonneg _)))).2
        fun x hx ↦ ?_
      refine (StrongDual.boundedSupSeminorm_le_iff 𝕜 F hB₂
        (mul_nonneg hM_pos.le (sub_nonneg.2 (ha_sum.sum_le_tsum s fun _ _ ↦ norm_nonneg _)))).2
        fun y hy ↦ ?_
      have hxy : p x * q y ≤ M := by
        have hx' : p x ≤ max 0 M₁ := (hM₁ (mem_image_of_mem p hx)).trans (le_max_right 0 M₁)
        have hy' : q y ≤ max 0 M₂ := (hM₂ (mem_image_of_mem q hy)).trans (le_max_right 0 M₂)
        have hmul := mul_le_mul hx' hy' (apply_nonneg q y) (le_max_left 0 M₁)
        dsimp only [M]
        linarith
      have hval : ((∑ m ∈ s, a m • (φ m).smulRight (ψ m)) - T) x y =
          ∑ m ∈ s, a m * φ m x * ψ m y - T x y := by
        simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          smul_eq_mul, mul_assoc]
      rw [hval]
      exact htail M s x y hxy hM_pos.le
    calc
      ContinuousLinearMap.boundedSupSeminorm 𝕜 E (StrongDual 𝕜 F) hB₁
          (StrongDual.continuous_boundedSupSeminorm 𝕜 F hB₂)
          ((∑ m ∈ s, a m • (φ m).smulRight (ψ m)) - T)
          ≤ M * (∑' m, ‖a m‖ - ∑ m ∈ s, ‖a m‖) := hsub_le
      _ < M * (ε / M) := mul_lt_mul_of_pos_left htail_lt hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  refine ⟨h1, fun x ↦ ?_⟩
  exact ((ContinuousLinearMap.applyₗ (StrongDual 𝕜 F) (RingHom.id 𝕜) x).hasSum h1).congr_fun
    fun m ↦ by
      simp only [ContinuousLinearMap.applyₗ_apply_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_smul]

/-- **Nuclear operator series representation**: when `E` is a nuclear Fréchet space and `F` is a
Fréchet space over `[RCLike 𝕜]`, every continuous linear operator `T : E →L[𝕜] StrongDual 𝕜 F`
expands as an unconditionally convergent series `T = ∑' m, a m • (φ m).smulRight (ψ m)` in
`E →L[𝕜] StrongDual 𝕜 F` with `∑ ‖a m‖ < ∞` and equicontinuous `(φ m)`, `(ψ m)`. -/
theorem IsNuclearSpace.exists_hasSum_operator_series
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE_fr : IsFrechetSpace 𝕜 E]
    [IsNuclearSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF_fr : IsFrechetSpace 𝕜 F]
    (T : E →L[𝕜] StrongDual 𝕜 F) :
    ∃ (a : ℕ → 𝕜) (φ : ℕ → StrongDual 𝕜 E) (ψ : ℕ → StrongDual 𝕜 F),
      Summable (fun m ↦ ‖a m‖) ∧
        (∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ m x, ‖φ m x‖ ≤ p x) ∧
        (∃ q : Seminorm 𝕜 F, Continuous q ∧ ∀ m y, ‖ψ m y‖ ≤ q y) ∧
        HasSum (fun m ↦ a m • (φ m).smulRight (ψ m)) T := by
  have := hE_fr.isUniformAddGroup
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have := hE_fr.firstCountableTopology
  have := hE_fr.barrelledSpace
  have := hF_fr.isUniformAddGroup
  have := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  have := hF_fr.firstCountableTopology
  let B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜 :=
    { toFun := fun x ↦ (T x).toLinearMap
      map_add' := fun x₁ x₂ ↦ by ext y; simp
      map_smul' := fun c x ↦ by ext y; simp }
  have hB₁ : ∀ y : F, Continuous fun x : E ↦ B x y := fun y ↦
    show Continuous fun x : E ↦ T x y from (continuous_eval_const y).comp T.continuous
  have hB₂ : ∀ x : E, Continuous (B x) := fun x ↦ (T x).continuous
  have hB_cont : Continuous fun z : E × F ↦ B z.1 z.2 :=
    LinearMap.continuous_uncurry_of_barrelledSpace B hB₁ hB₂
  have hΛ : ∃ Λ : StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F),
      ∀ x y, Λ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) = B x y :=
    (LocallyConvex.CompletedProjectiveTensor.exists_strongDual_iff_continuous B).2 hB_cont
  obtain ⟨a, φ, ψ, ha_sum, ⟨p, hp, hφ⟩, ⟨q, hq, hψ⟩, hsum⟩ :=
    (IsNuclearSpace.bilinear_series_representation_iff B).1 hΛ
  exact ⟨a, φ, ψ, ha_sum, ⟨p, hp, hφ⟩, ⟨q, hq, hψ⟩,
    (hasSum_smulRight_of_bilinear_hasSum ha_sum hp hq hφ hψ hsum).1⟩

/-- **Operator series characterization**: a linear map `T : E →ₗ[𝕜] StrongDual 𝕜 F` from a
nuclear Fréchet space `E` to the strong dual of a Fréchet space `F` is continuous if and only if
it admits an `ℓ¹`-weighted series representation over equicontinuous dual sequences `(φ m)` and
`(ψ m)`. -/
theorem IsNuclearSpace.operator_series_representation_iff
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE_fr : IsFrechetSpace 𝕜 E]
    [IsNuclearSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF_fr : IsFrechetSpace 𝕜 F]
    (T : E →ₗ[𝕜] StrongDual 𝕜 F) :
    Continuous T ↔
      ∃ (a : ℕ → 𝕜) (φ : ℕ → StrongDual 𝕜 E) (ψ : ℕ → StrongDual 𝕜 F),
        Summable (fun m ↦ ‖a m‖) ∧
          (∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ m x, ‖φ m x‖ ≤ p x) ∧
          (∃ q : Seminorm 𝕜 F, Continuous q ∧ ∀ m y, ‖ψ m y‖ ≤ q y) ∧
          ∀ x, HasSum (fun m ↦ (a m * φ m x) • ψ m) (T x) := by
  have := hE_fr.isUniformAddGroup
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have := hF_fr.isUniformAddGroup
  have := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  constructor
  · intro hT
    let Tclm : E →L[𝕜] StrongDual 𝕜 F := ⟨T, hT⟩
    obtain ⟨a, φ, ψ, ha_sum, ⟨p, hp, hφ⟩, ⟨q, hq, hψ⟩, hsum⟩ :=
      IsNuclearSpace.exists_hasSum_operator_series Tclm
    refine ⟨a, φ, ψ, ha_sum, ⟨p, hp, hφ⟩, ⟨q, hq, hψ⟩, fun x ↦ ?_⟩
    exact ((ContinuousLinearMap.applyₗ (StrongDual 𝕜 F) (RingHom.id 𝕜) x).hasSum hsum).congr_fun
      fun m ↦ by
        simp only [ContinuousLinearMap.applyₗ_apply_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, smul_smul]
  · rintro ⟨a, φ, ψ, ha_sum, ⟨p, hp, hφ⟩, ⟨q, hq, hψ⟩, hsum⟩
    refine WithSeminorms.continuous_of_isBounded (PolynormableSpace.withSeminorms 𝕜 E)
      (StrongDual.withSeminorms_boundedSupSeminorm 𝕜 F) T fun ⟨B, hB⟩ ↦ ?_
    obtain ⟨M, hM⟩ := q.isBornivorous_of_continuous hq B hB
    let C : ℝ := ∑' m, ‖a m‖
    let K : ℝ := C * max 0 M
    have hK : 0 ≤ K := mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (le_max_left 0 M)
    let Knn : ℝ≥0 := ⟨K, hK⟩
    refine ⟨{(⟨p, hp⟩)}, Knn, fun x ↦ ?_⟩
    rw [Finset.sup_singleton]
    change StrongDual.boundedSupSeminorm 𝕜 F hB (T x) ≤ K * p x
    refine (StrongDual.boundedSupSeminorm_le_iff 𝕜 F hB
      (mul_nonneg hK (apply_nonneg p x))).2 fun y hy ↦ ?_
    have hsum_xy : HasSum (fun m ↦ a m * φ m x * ψ m y) (T x y) := by
      simpa only [ContinuousLinearMap.applyₗ_apply_apply, smul_apply, smul_eq_mul,
        mul_assoc] using (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) y).hasSum (hsum x)
    have hterm_le : ∀ m, ‖a m * φ m x * ψ m y‖ ≤ ‖a m‖ * (p x * max 0 M) := fun m ↦ by
      rw [norm_mul, norm_mul, mul_assoc]
      have hy' : q y ≤ max 0 M := (hM (mem_image_of_mem q hy)).trans (le_max_right 0 M)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hφ m x) ((hψ m y).trans hy') (norm_nonneg _) (apply_nonneg p x))
        (norm_nonneg _)
    have hsumm : Summable fun m ↦ ‖a m * φ m x * ψ m y‖ :=
      (ha_sum.mul_right (p x * max 0 M)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    calc
      ‖T x y‖ = ‖∑' m, a m * φ m x * ψ m y‖ := by rw [hsum_xy.tsum_eq]
      _ ≤ ∑' m, ‖a m * φ m x * ψ m y‖ := norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' m, ‖a m‖ * (p x * max 0 M) :=
        hsumm.tsum_le_tsum hterm_le (ha_sum.mul_right (p x * max 0 M))
      _ = K * p x := by rw [tsum_mul_right]; dsimp only [K, C]; ring

end NuclearSeriesTheorem

end BilinearAndSeriesRepresentations

/-! ### 3. Tensor–operator isomorphism and Nuclear Fréchet Kernel Theorem -/

section NuclearKernelTheorem

section StrongDualTensorCLM

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE_fr : IsFrechetSpace 𝕜 E]
  [IsNuclearSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul 𝕜 F]
  [PolynormableSpace 𝕜 F] [T2Space F] [CompleteSpace F]

/-- **Tensor–operator isomorphism**: for any nuclear Fréchet space `E` and complete Hausdorff
polynormable space `F` over `[RCLike 𝕜]`,
`CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] (E →L[𝕜] F)`, sending `tmul φ y` to the
rank-one operator `φ.smulRight y`. -/
noncomputable def IsNuclearSpace.strongDualCompletedProjectiveTensorCLE :
    LocallyConvex.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] (E →L[𝕜] F) :=
  let _ : IsUniformAddGroup E := hE_fr.isUniformAddGroup
  let _ : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let _ : FirstCountableTopology E := hE_fr.firstCountableTopology
  let _ : BornologicalSpace 𝕜 E := FirstCountableTopology.instBornologicalSpace
  let _ : IsNuclearSpace 𝕜 (StrongDual 𝕜 E) := IsNuclearSpace.strongDual_of_isFrechetSpace
  let _ : CompleteSpace (E →L[𝕜] F) := BornologicalSpace.continuousLinearMap_completeSpace
  LocallyConvex.CompletedProjectiveTensor.strongDualEquivCLMOfNuclearLeft
    IsNuclearSpace.closure_finiteRange_clm_left

@[grind =]
theorem IsNuclearSpace.strongDualCompletedProjectiveTensorCLE_tmul
    (φ : StrongDual 𝕜 E) (y : F) :
    IsNuclearSpace.strongDualCompletedProjectiveTensorCLE
        (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 (StrongDual 𝕜 E) F φ y) =
      φ.smulRight y := by
  let _ : IsUniformAddGroup E := hE_fr.isUniformAddGroup
  let _ : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let _ : FirstCountableTopology E := hE_fr.firstCountableTopology
  let _ : BornologicalSpace 𝕜 E := FirstCountableTopology.instBornologicalSpace
  let _ : IsNuclearSpace 𝕜 (StrongDual 𝕜 E) := IsNuclearSpace.strongDual_of_isFrechetSpace
  let _ : CompleteSpace (E →L[𝕜] F) := BornologicalSpace.continuousLinearMap_completeSpace
  exact LocallyConvex.CompletedProjectiveTensor.strongDualEquivCLMOfNuclearLeft_tmul _ φ y

end StrongDualTensorCLM

section KernelEquivalence

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE_fr : IsFrechetSpace 𝕜 E]
  [IsNuclearSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF_fr : IsFrechetSpace 𝕜 F]

/-- **Nuclear Fréchet Kernel Theorem**: for a nuclear Fréchet space `E` and a Fréchet space `F`
over `[RCLike 𝕜]`, the canonical correspondence `T ↦ (x ⊗ y ↦ T x y)` gives a topological linear
isomorphism `(E →L[𝕜] StrongDual 𝕜 F) ≃L[𝕜] StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F)`. -/
noncomputable def IsNuclearSpace.clmStrongDualEquivStrongDualCompletedProjectiveTensor :
    (E →L[𝕜] StrongDual 𝕜 F) ≃L[𝕜]
      StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
  let _ : IsUniformAddGroup E := hE_fr.isUniformAddGroup
  let _ : FirstCountableTopology E := hE_fr.firstCountableTopology
  let _ : BarrelledSpace 𝕜 E := hE_fr.barrelledSpace
  let _ : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let _ : IsUniformAddGroup F := hF_fr.isUniformAddGroup
  let _ : FirstCountableTopology F := hF_fr.firstCountableTopology
  let _ : ContinuousSMul 𝕜 F := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  let _ : PolynormableSpace 𝕜 (StrongDual 𝕜 F) :=
    (StrongDual.withSeminorms_boundedSupSeminorm 𝕜 F).toPolynormableSpace
  let mkB (T : E →L[𝕜] StrongDual 𝕜 F) : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜 :=
    { toFun := fun x ↦ (T x).toLinearMap
      map_add' := fun x₁ x₂ ↦ by ext y; simp
      map_smul' := fun c x ↦ by ext y; simp }
  let toDualFun (T : E →L[𝕜] StrongDual 𝕜 F) :
      StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
    let f₀ : LocallyConvex.ProjectiveTensor 𝕜 E F →ₗ[𝕜] 𝕜 :=
      (TensorProduct.lift (mkB T)).comp
        (LocallyConvex.ProjectiveTensor.equiv 𝕜 E F).toLinearMap
    ContinuousLinearMap.fromCompletion
      { toLinearMap := f₀
        cont := by
          have hB_cont : Continuous fun z : E × F ↦ mkB T z.1 z.2 :=
            LinearMap.continuous_uncurry_of_barrelledSpace (mkB T)
              (fun y ↦ show Continuous fun x : E ↦ T x y from
                (continuous_eval_const y).comp T.continuous)
              (fun x ↦ (T x).continuous)
          obtain ⟨p, q, hp, hq, hB⟩ :=
            exists_seminorm_prod_bound_of_continuous_bilinear hB_cont
          refine WithSeminorms.continuous_of_isBounded
            (LocallyConvex.ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F))
            (norm_withSeminorms 𝕜 𝕜) f₀ fun _ ↦ ?_
          refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, 1, fun u ↦ ?_⟩
          rw [Finset.sup_singleton, one_smul]
          change ‖TensorProduct.lift (mkB T) u.toTensorProduct‖ ≤
            (p.projectiveTensor q) u.toTensorProduct
          have hB' : ∀ x y, ‖mkB T x y‖ ≤ 1 * p x * q y := fun x y ↦ by
            simpa only [one_mul] using hB x y
          exact (Seminorm.apply_lift_le_mul_projectiveTensor p q (normSeminorm 𝕜 𝕜) (mkB T)
            hB' u.toTensorProduct).trans_eq (one_mul _) }
  let fromDualFun (Λ : StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F)) :
      E →L[𝕜] StrongDual 𝕜 F :=
    let sliceF (x : E) : StrongDual 𝕜 F :=
      Λ.comp ((UniformSpace.Completion.toComplL (S := 𝕜)).comp
        ⟨LocallyConvex.ProjectiveTensor.tmul 𝕜 E F x,
          LocallyConvex.ProjectiveTensor.continuous_tmul_right x⟩)
    let sliceLin : E →ₗ[𝕜] StrongDual 𝕜 F :=
      { toFun := sliceF
        map_add' := fun x₁ x₂ ↦ by
          ext y
          change Λ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F (x₁ + x₂) y) =
            Λ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x₁ y) +
            Λ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x₂ y)
          simp only [map_add, LinearMap.add_apply]
        map_smul' := fun c x ↦ by
          ext y
          change Λ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F (c • x) y) =
            c • Λ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)
          simp only [map_smul, LinearMap.smul_apply] }
    { toLinearMap := sliceLin
      cont := by
        let B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜 :=
          { toFun := fun x ↦
              { toFun := fun y ↦ Λ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)
                map_add' := fun y₁ y₂ ↦ by simp only [map_add]
                map_smul' := fun c y ↦ by simp only [map_smul, RingHom.id_apply, smul_eq_mul] }
            map_add' := fun x₁ x₂ ↦ by
              ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
            map_smul' := fun c x ↦ by
              ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
                RingHom.id_apply] }
        obtain ⟨p, q, hp, hq, hB_le⟩ :=
          (LocallyConvex.CompletedProjectiveTensor.exists_strongDual_iff B).1 ⟨Λ, fun _ _ ↦ rfl⟩
        refine WithSeminorms.continuous_of_isBounded (PolynormableSpace.withSeminorms 𝕜 E)
          (StrongDual.withSeminorms_boundedSupSeminorm 𝕜 F) sliceLin fun ⟨B₂, hB₂⟩ ↦ ?_
        obtain ⟨M₂, hM₂⟩ := q.isBornivorous_of_continuous hq B₂ hB₂
        let Mnn : ℝ≥0 := ⟨max 0 M₂, le_max_left 0 M₂⟩
        refine ⟨{(⟨p, hp⟩)}, Mnn, fun x ↦ ?_⟩
        rw [Finset.sup_singleton]
        change StrongDual.boundedSupSeminorm 𝕜 F hB₂ (sliceLin x) ≤ max 0 M₂ * p x
        refine (StrongDual.boundedSupSeminorm_le_iff 𝕜 F hB₂
          (mul_nonneg (le_max_left 0 M₂) (apply_nonneg p x))).2 fun y hy ↦ ?_
        change ‖B x y‖ ≤ max 0 M₂ * p x
        have hy' : q y ≤ max 0 M₂ := (hM₂ (mem_image_of_mem q hy)).trans (le_max_right 0 M₂)
        exact (hB_le x y).trans
          ((mul_le_mul_of_nonneg_left hy' (apply_nonneg p x)).trans_eq (mul_comm _ _)) }
  have hto_tmul : ∀ (T : E →L[𝕜] StrongDual 𝕜 F) (x : E) (y : F),
      toDualFun T (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) = T x y :=
    fun T x y ↦ by
      simp [toDualFun, LocallyConvex.CompletedProjectiveTensor.tmul_apply, mkB]
  have hfrom_apply : ∀ (Λ : StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F))
      (x : E) (y : F),
      fromDualFun Λ x y = Λ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) :=
    fun _ _ _ ↦ rfl
  let toDualLM : (E →L[𝕜] StrongDual 𝕜 F) →ₗ[𝕜]
      StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
    { toFun := toDualFun
      map_add' := fun T₁ T₂ ↦ by
        apply LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext
        intro x y
        simp only [add_apply, hto_tmul]
      map_smul' := fun c T ↦ by
        apply LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext
        intro x y
        simp only [smul_apply, RingHom.id_apply, smul_eq_mul, hto_tmul] }
  let fromDualLM : StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) →ₗ[𝕜]
      (E →L[𝕜] StrongDual 𝕜 F) :=
    { toFun := fromDualFun
      map_add' := fun Λ₁ Λ₂ ↦ by
        ext x y
        change (Λ₁ + Λ₂) (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) =
          Λ₁ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) +
          Λ₂ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)
        rfl
      map_smul' := fun c Λ ↦ by
        ext x y
        change (c • Λ) (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) =
          c * Λ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)
        rfl }
  { toLinearMap := toDualLM
    invFun := fromDualLM
    left_inv := fun T ↦ by
      ext x y
      change fromDualFun (toDualFun T) x y = T x y
      rw [hfrom_apply]
      exact hto_tmul T x y
    right_inv := fun Λ ↦ by
      apply LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext
      intro x y
      exact hto_tmul (fromDualFun Λ) x y
    continuous_toFun := by
      refine WithSeminorms.continuous_of_isBounded
        (ContinuousLinearMap.withSeminorms_boundedSupSeminorm 𝕜 E (StrongDual 𝕜 F)
          (StrongDual.withSeminorms_boundedSupSeminorm 𝕜 F))
        (StrongDual.withSeminorms_boundedSupSeminorm 𝕜
          (LocallyConvex.CompletedProjectiveTensor 𝕜 E F))
        toDualLM fun ⟨Ω, hΩ⟩ ↦ ?_
      obtain ⟨Ω₁, Ω₂, hΩ₁, hΩ₂, hΩ_sub⟩ :=
        IsNuclearSpace.exists_isVonNBounded_subset_closedAbsConvexHull_tmul hΩ
      refine ⟨{(⟨Ω₁, hΩ₁⟩, ⟨Ω₂, hΩ₂⟩)}, 1, fun T ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]
      let M : ℝ := ContinuousLinearMap.boundedSupSeminorm 𝕜 E (StrongDual 𝕜 F) hΩ₁
        (StrongDual.continuous_boundedSupSeminorm 𝕜 F hΩ₂) T
      have hM0 : 0 ≤ M := apply_nonneg _ T
      refine (StrongDual.boundedSupSeminorm_le_iff 𝕜
        (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) hΩ hM0).2 fun z hz ↦ ?_
      let S : Set (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
        {w | ‖toDualFun T w‖ ≤ M}
      have hS_closed : IsClosed S :=
        isClosed_le (continuous_norm.comp (toDualFun T).continuous) continuous_const
      have hS_abs : AbsConvex 𝕜 S := by
        refine ⟨balanced_iff_smul_mem.2 fun c hc w hw ↦ ?_,
          fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
        · change ‖toDualFun T (c • w)‖ ≤ M
          rw [map_smul, norm_smul]
          exact (mul_le_mul hc hw (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
        · change ‖toDualFun T (a • w₁ + b • w₂)‖ ≤ M
          have hw₁' : ‖toDualFun T w₁‖ ≤ M := hw₁
          have hw₂' : ‖toDualFun T w₂‖ ≤ M := hw₂
          have hnorm : ∀ c : 𝕜, 0 ≤ c → ‖c‖ = RCLike.re c := fun c hc ↦ by
            rw [RCLike.nonneg_iff] at hc
            have hcr : c = (RCLike.re c : 𝕜) := by
              conv_lhs => rw [← RCLike.re_add_im c, hc.2]; simp
            calc
              ‖c‖ = ‖(RCLike.re c : 𝕜)‖ := congrArg norm hcr
              _ = RCLike.re c := by rw [RCLike.norm_ofReal, abs_of_nonneg hc.1]
          have hre : RCLike.re a + RCLike.re b = 1 := by simpa using congrArg RCLike.re hab
          calc
            ‖toDualFun T (a • w₁ + b • w₂)‖
                ≤ ‖toDualFun T (a • w₁)‖ + ‖toDualFun T (b • w₂)‖ := by
                  rw [map_add]; exact norm_add_le _ _
            _ = ‖a‖ * ‖toDualFun T w₁‖ + ‖b‖ * ‖toDualFun T w₂‖ := by
                  rw [map_smul, map_smul, norm_smul, norm_smul]
            _ ≤ ‖a‖ * M + ‖b‖ * M := by gcongr
            _ = (RCLike.re a + RCLike.re b) * M := by rw [hnorm a ha, hnorm b hb]; ring
            _ = M := by rw [hre, one_mul]
      have hgen_sub : Set.image2
          (fun x y ↦ LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) Ω₁ Ω₂ ⊆ S := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        change ‖toDualFun T (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y)‖ ≤ M
        rw [hto_tmul]
        exact (StrongDual.apply_le_boundedSupSeminorm 𝕜 F hΩ₂ (T x) hy).trans
          (ContinuousLinearMap.apply_le_boundedSupSeminorm 𝕜 E (StrongDual 𝕜 F) hΩ₁
            (StrongDual.continuous_boundedSupSeminorm 𝕜 F hΩ₂) T hx)
      exact (hΩ_sub.trans (closedAbsConvexHull_min hgen_sub hS_abs hS_closed)) hz
    continuous_invFun := by
      refine WithSeminorms.continuous_of_isBounded
        (StrongDual.withSeminorms_boundedSupSeminorm 𝕜
          (LocallyConvex.CompletedProjectiveTensor 𝕜 E F))
        (ContinuousLinearMap.withSeminorms_boundedSupSeminorm 𝕜 E (StrongDual 𝕜 F)
          (StrongDual.withSeminorms_boundedSupSeminorm 𝕜 F))
        fromDualLM fun ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩⟩ ↦ ?_
      let Ω : Set (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
        Set.image2 (fun x y ↦ LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) B₁ B₂
      have hΩ : IsVonNBounded 𝕜 Ω := isVonNBounded_image2_tmul hB₁ hB₂
      refine ⟨{⟨Ω, hΩ⟩}, 1, fun Λ ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]
      refine (ContinuousLinearMap.boundedSupSeminorm_le_iff 𝕜 E (StrongDual 𝕜 F) hB₁
        (StrongDual.continuous_boundedSupSeminorm 𝕜 F hB₂) (apply_nonneg _ Λ)).2 fun x hx ↦ ?_
      refine (StrongDual.boundedSupSeminorm_le_iff 𝕜 F hB₂ (apply_nonneg _ Λ)).2 fun y hy ↦ ?_
      change ‖fromDualFun Λ x y‖ ≤ _
      rw [hfrom_apply]
      exact StrongDual.apply_le_boundedSupSeminorm 𝕜
        (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) hΩ Λ ⟨x, hx, y, hy, rfl⟩ }

@[grind =]
theorem IsNuclearSpace.clmStrongDualEquivStrongDualCompletedProjectiveTensor_apply_tmul
    (T : E →L[𝕜] StrongDual 𝕜 F) (x : E) (y : F) :
    IsNuclearSpace.clmStrongDualEquivStrongDualCompletedProjectiveTensor T
        (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      T x y := by
  dsimp only [IsNuclearSpace.clmStrongDualEquivStrongDualCompletedProjectiveTensor]
  simp [LocallyConvex.CompletedProjectiveTensor.tmul_apply]

@[simp, grind =]
theorem IsNuclearSpace.clmStrongDualEquivStrongDualCompletedProjectiveTensor_symm_apply
    (Λ : StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F)) (x : E) (y : F) :
    (IsNuclearSpace.clmStrongDualEquivStrongDualCompletedProjectiveTensor
        (𝕜 := 𝕜) (E := E) (F := F)).symm Λ x y =
      Λ (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) :=
  (IsNuclearSpace.clmStrongDualEquivStrongDualCompletedProjectiveTensor_apply_tmul _ x y).symm.trans
    (by rw [ContinuousLinearEquiv.apply_symm_apply])

/-- **Tensor–dual isomorphism for Fréchet spaces**: when `E` is nuclear Fréchet and `F` is Fréchet
over `[RCLike 𝕜]`,
`(StrongDual 𝕜 E) ⊗̂_π (StrongDual 𝕜 F) ≃L[𝕜] StrongDual 𝕜 (E ⊗̂_π F)`. -/
noncomputable def LocallyConvex.CompletedProjectiveTensor.strongDualTensorStrongDualCLE :
    LocallyConvex.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) ≃L[𝕜]
      StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
  let _ : IsUniformAddGroup F := hF_fr.isUniformAddGroup
  let _ : ContinuousSMul 𝕜 F := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  let _ : FirstCountableTopology F := hF_fr.firstCountableTopology
  let _ : BornologicalSpace 𝕜 F := FirstCountableTopology.instBornologicalSpace
  let _ : IsUniformAddGroup (StrongDual 𝕜 F) := inferInstance
  let _ : ContinuousSMul 𝕜 (StrongDual 𝕜 F) := inferInstance
  let _ : PolynormableSpace 𝕜 (StrongDual 𝕜 F) :=
    (StrongDual.withSeminorms_boundedSupSeminorm 𝕜 F).toPolynormableSpace
  let _ : T2Space (StrongDual 𝕜 F) := inferInstance
  let _ : CompleteSpace (StrongDual 𝕜 F) := BornologicalSpace.continuousLinearMap_completeSpace
  (IsNuclearSpace.strongDualCompletedProjectiveTensorCLE
      (𝕜 := 𝕜) (E := E) (F := StrongDual 𝕜 F)).trans
    (IsNuclearSpace.clmStrongDualEquivStrongDualCompletedProjectiveTensor
      (𝕜 := 𝕜) (E := E) (F := F))

@[grind =]
theorem LocallyConvex.CompletedProjectiveTensor.strongDualTensorStrongDualCLE_apply_tmul
    (φ : StrongDual 𝕜 E) (ψ : StrongDual 𝕜 F) (x : E) (y : F) :
    LocallyConvex.CompletedProjectiveTensor.strongDualTensorStrongDualCLE
        (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) φ ψ)
        (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      φ x * ψ y := by
  let _ : IsUniformAddGroup F := hF_fr.isUniformAddGroup
  let _ : ContinuousSMul 𝕜 F := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  let _ : FirstCountableTopology F := hF_fr.firstCountableTopology
  let _ : BornologicalSpace 𝕜 F := FirstCountableTopology.instBornologicalSpace
  let _ : IsUniformAddGroup (StrongDual 𝕜 F) := inferInstance
  let _ : ContinuousSMul 𝕜 (StrongDual 𝕜 F) := inferInstance
  let _ : PolynormableSpace 𝕜 (StrongDual 𝕜 F) :=
    (StrongDual.withSeminorms_boundedSupSeminorm 𝕜 F).toPolynormableSpace
  let _ : T2Space (StrongDual 𝕜 F) := inferInstance
  let _ : CompleteSpace (StrongDual 𝕜 F) := BornologicalSpace.continuousLinearMap_completeSpace
  dsimp only [LocallyConvex.CompletedProjectiveTensor.strongDualTensorStrongDualCLE]
  rw [ContinuousLinearEquiv.trans_apply,
    IsNuclearSpace.clmStrongDualEquivStrongDualCompletedProjectiveTensor_apply_tmul,
    IsNuclearSpace.strongDualCompletedProjectiveTensorCLE_tmul,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

end KernelEquivalence

end NuclearKernelTheorem

/-! ### 4. Schwartz Kernel Theorem and non-vacuity witness -/

section SchwartzKernelTheorem

namespace SchwartzMap

/-- **Schwartz tensor–operator isomorphism**:
`𝓢'(ℝ^m, ℂ) ⊗̂_π 𝓢(ℝ^n, ℂ) ≃L[ℂ] (𝓢(ℝ^m, ℂ) →L[ℂ] 𝓢(ℝ^n, ℂ))`, sending a pure tensor
`tmul φ g` to the rank-one operator `φ.smulRight g`. -/
noncomputable def strongDualCompletedProjectiveTensorEquivCLM (m n : ℕ) :
    LocallyConvex.CompletedProjectiveTensor ℂ
        (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ]
      (𝓢(EuclideanSpace ℝ (Fin m), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :=
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isNuclearSpace m
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsUniformAddGroup 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    IsFrechetSpace.isUniformAddGroup (𝕜 := ℂ)
  let _ : T2Space 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := IsFrechetSpace.t2Space (𝕜 := ℂ)
  let _ : CompleteSpace 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    IsFrechetSpace.completeSpace (𝕜 := ℂ)
  let _ : ContinuousSMul ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (PolynormableSpace.withSeminorms ℂ _).continuousSMul
  IsNuclearSpace.strongDualCompletedProjectiveTensorCLE

@[grind =]
theorem strongDualCompletedProjectiveTensorEquivCLM_tmul (m n : ℕ)
    (φ : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    strongDualCompletedProjectiveTensorEquivCLM m n
        (LocallyConvex.CompletedProjectiveTensor.tmul ℂ _ _ φ g) =
      φ.smulRight g := by
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isNuclearSpace m
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsUniformAddGroup 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    IsFrechetSpace.isUniformAddGroup (𝕜 := ℂ)
  let _ : T2Space 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := IsFrechetSpace.t2Space (𝕜 := ℂ)
  let _ : CompleteSpace 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    IsFrechetSpace.completeSpace (𝕜 := ℂ)
  let _ : ContinuousSMul ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (PolynormableSpace.withSeminorms ℂ _).continuousSMul
  exact IsNuclearSpace.strongDualCompletedProjectiveTensorCLE_tmul φ g

/-- **Tensor–dual Schwartz isomorphism**:
`𝓢'(ℝ^m, ℂ) ⊗̂_π 𝓢'(ℝ^n, ℂ) ≃L[ℂ] 𝓢'(ℝ^{m + n}, ℂ)`, sending `tmul φ ψ` to the distribution
pairing `tensorMul f g ↦ φ f * ψ g`. -/
noncomputable def strongDualTensorStrongDualCLE (m n : ℕ) :
    LocallyConvex.CompletedProjectiveTensor ℂ
        (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
        (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ≃L[ℂ]
      StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ) :=
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isNuclearSpace m
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.isFrechetSpace
  (LocallyConvex.CompletedProjectiveTensor.strongDualTensorStrongDualCLE
      (𝕜 := ℂ) (E := 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
      (F := 𝓢(EuclideanSpace ℝ (Fin n), ℂ))).trans
    ((completedProjectiveTensorCLE m n).arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ))

@[grind =]
theorem strongDualTensorStrongDualCLE_apply_tensorMul (m n : ℕ)
    (φ : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (ψ : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    strongDualTensorStrongDualCLE m n
        (LocallyConvex.CompletedProjectiveTensor.tmul ℂ _ _ φ ψ) (tensorMul f g) =
      φ f * ψ g := by
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isNuclearSpace m
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.isFrechetSpace
  dsimp only [strongDualTensorStrongDualCLE]
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.refl_apply, ← completedProjectiveTensorCLE_tmul m n f g,
    ContinuousLinearEquiv.symm_apply_apply,
    LocallyConvex.CompletedProjectiveTensor.strongDualTensorStrongDualCLE_apply_tmul]

/-- **Schwartz Kernel Theorem**:
`(𝓢(ℝ^m, ℂ) →L[ℂ] 𝓢'(ℝ^n, ℂ)) ≃L[ℂ] 𝓢'(ℝ^{m + n}, ℂ)`, sending a continuous linear operator
`T` to the unique tempered distribution `K` satisfying `K (tensorMul f g) = T f g` for all
Schwartz functions `f, g`. -/
noncomputable def kernelTheoremCLE (m n : ℕ) :
    (𝓢(EuclideanSpace ℝ (Fin m), ℂ) →L[ℂ]
        StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ≃L[ℂ]
      StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ) :=
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isNuclearSpace m
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.isFrechetSpace
  (IsNuclearSpace.clmStrongDualEquivStrongDualCompletedProjectiveTensor
      (𝕜 := ℂ) (E := 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
      (F := 𝓢(EuclideanSpace ℝ (Fin n), ℂ))).trans
    ((completedProjectiveTensorCLE m n).arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ))

@[grind =]
theorem kernelTheoremCLE_apply_tensorMul (m n : ℕ)
    (T : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) →L[ℂ]
      StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    kernelTheoremCLE m n T (tensorMul f g) = T f g := by
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isNuclearSpace m
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.isFrechetSpace
  dsimp only [kernelTheoremCLE]
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.refl_apply, ← completedProjectiveTensorCLE_tmul m n f g,
    ContinuousLinearEquiv.symm_apply_apply,
    IsNuclearSpace.clmStrongDualEquivStrongDualCompletedProjectiveTensor_apply_tmul]

@[grind =]
theorem kernelTheoremCLE_symm_apply_tensorMul (m n : ℕ)
    (K : StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ))
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (kernelTheoremCLE m n).symm K f g = K (tensorMul f g) := by
  rw [← kernelTheoremCLE_apply_tensorMul m n ((kernelTheoremCLE m n).symm K) f g,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Concrete non-vacuity witness for the Schwartz Kernel Theorem using multidimensional Hermite
functions `hermitePiSchwartz` and Hermite coefficient functionals `hermiteCoeffCLM`. -/
theorem kernelTheorem_hermite_witness (m n : ℕ) :
    Nontrivial 𝓢(EuclideanSpace ℝ (Fin m), ℂ) ∧
      Nontrivial 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ∧
      kernelTheoremCLE m n ((hermiteCoeffCLM m 0).smulRight (hermiteCoeffCLM n 0))
          (tensorMul (hermitePiSchwartz m 0) (hermitePiSchwartz n 0)) = 1 ∧
      strongDualTensorStrongDualCLE m n
          (LocallyConvex.CompletedProjectiveTensor.tmul ℂ _ _
            (hermiteCoeffCLM m 0) (hermiteCoeffCLM n 0))
          (tensorMul (hermitePiSchwartz m 0) (hermitePiSchwartz n 0)) = 1 ∧
      strongDualCompletedProjectiveTensorEquivCLM m n
          (LocallyConvex.CompletedProjectiveTensor.tmul ℂ _ _
            (hermiteCoeffCLM m 0) (hermitePiSchwartz n 0))
          (hermitePiSchwartz m 0) ≠ 0 := by
  refine ⟨nontrivial_euclideanSpace m, nontrivial_euclideanSpace n, ?_, ?_, ?_⟩
  · rw [kernelTheoremCLE_apply_tensorMul, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, hermiteCoeffCLM_hermitePiSchwartz, hermiteCoeffCLM_hermitePiSchwartz]
    simp
  · rw [strongDualTensorStrongDualCLE_apply_tensorMul,
      hermiteCoeffCLM_hermitePiSchwartz, hermiteCoeffCLM_hermitePiSchwartz]
    simp
  · rw [strongDualCompletedProjectiveTensorEquivCLM_tmul,
      ContinuousLinearMap.smulRight_apply, hermiteCoeffCLM_hermitePiSchwartz]
    simp [hermitePiSchwartz_zero_ne_zero n]

end SchwartzMap

end SchwartzKernelTheorem
