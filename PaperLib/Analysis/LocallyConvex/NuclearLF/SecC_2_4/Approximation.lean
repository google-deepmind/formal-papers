/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_4.InjectiveTensor
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_4.Reflexivity
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Locally Convex Approximation Property, Injective Operator Embeddings, and `E' ⊗̂_π F ≃ (E →L F)`

This module establishes the locally convex approximation property for nuclear spaces and the
canonical identification between completed topological tensor products `(StrongDual 𝕜 E) ⊗̂_π F`
and spaces of continuous linear operators `E →L[𝕜] F`:

## Main declarations

1. **Exact injective cross-norm embedding into `E →L[𝕜] F`**:
   - `LocallyConvex.InjectiveTensorProduct.toCLMLinear`,
     `InjectiveTensorProduct.toCLMLinear_injective`:
     canonical injective map `InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F →ₗ[𝕜] (E →L[𝕜] F)`
     sending `φ ⊗ₜ y` to the rank-one operator `x ↦ φ x • y`.
   - `ContinuousLinearMap.boundedSupSeminorm_toCLMLinear_eq`: exact isometric identity between
     bounded-convergence supremum seminorms on `E →L[𝕜] F` and injective cross-seminorms on
     `InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F`.
   - `LocallyConvex.InjectiveTensorProduct.toContinuousLinearMap`,
     `LocallyConvex.CompletedInjectiveTensorProduct.toContinuousLinearMap`,
     `LocallyConvex.CompletedInjectiveTensorProduct.equivCLMOfDenseFiniteRange`: uniform embeddings
     into `E →L[𝕜] F`, exact range characterization as finite-rank operators and their closure,
     and continuous linear equivalence when finite-rank operators are dense.
2. **Locally convex approximation property for nuclear spaces**:
   - `LocallyConvex.HasCompactApproximationProperty`: compact-convergence finite-rank approximation
     of the identity, equivalent to `TauCeti.HasApproximationProperty` in the normed case.
   - `IsNuclearSpace.exists_finiteRange_sub_lt_of_isVonNBounded`,
     `IsNuclearSpace.hasCompactApproximationProperty`: every nuclear space admits finite-rank
     approximations to the identity uniformly on arbitrary von Neumann bounded sets.
   - `IsNuclearSpace.closure_finiteRange_clm_left`,
     `IsNuclearSpace.closure_finiteRange_clm_right`,
     `IsNuclearSpace.closure_finiteRange_clm_of_strongDual`: density of finite-rank operators in
     `E →L[𝕜] F` when `E` is nuclear, when `F` is nuclear, or when `E` is Hausdorff barrelled
     Montel with nuclear strong dual.
3. **Topological tensor-operator isomorphism**:
   - `LocallyConvex.CompletedProjectiveTensor.strongDualEquivCLMOfNuclearLeft`:
     `(StrongDual 𝕜 E) ⊗̂_π F ≃L[𝕜] (E →L[𝕜] F)`.
   - `LocallyConvex.euclideanFinTwo_strongDualCompletedProjectiveTensorCLE_witness`: concrete
     non-vacuity witness on `EuclideanSpace 𝕜 (Fin 2)`.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped CompactConvergenceCLM ComplexOrder NNReal Pointwise TensorProduct UniformConvergence

/-! ### 1. Algebraic and isometric embedding `(StrongDual 𝕜 E) ⊗_ε F ↪ (E →L[𝕜] F)` -/

section InjectiveEmbedding

namespace LocallyConvex

section LinearMapAndIsometry

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]

/-- Canonical linear map `InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F →ₗ[𝕜] (E →L[𝕜] F)` sending
`φ ⊗ₜ y` to `φ.smulRight y` (`x ↦ φ x • y`). -/
def InjectiveTensorProduct.toCLMLinear :
    InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F →ₗ[𝕜] (E →L[𝕜] F) :=
  (TensorProduct.lift
    { toFun := fun φ ↦ φ.smulRightₗ
      map_add' := fun _ _ ↦ by ext y x; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext y x; simp [smul_smul] }).comp
    (InjectiveTensorProduct.equiv 𝕜 (StrongDual 𝕜 E) F).toLinearMap

variable {𝕜 E F}

@[simp, grind =]
theorem InjectiveTensorProduct.toCLMLinear_tmul (φ : StrongDual 𝕜 E) (y : F) :
    InjectiveTensorProduct.toCLMLinear 𝕜 E F
        (InjectiveTensorProduct.tmul 𝕜 (StrongDual 𝕜 E) F φ y) =
      φ.smulRight y := rfl

@[simp, grind =]
theorem InjectiveTensorProduct.toCLMLinear_mk_tmul (φ : StrongDual 𝕜 E) (y : F) :
    InjectiveTensorProduct.toCLMLinear 𝕜 E F ⟨φ ⊗ₜ[𝕜] y⟩ = φ.smulRight y := rfl

/-- Pointwise evaluation formula for `InjectiveTensorProduct.toCLMLinear` on a pure tensor. -/
theorem InjectiveTensorProduct.toCLMLinear_tmul_apply (φ : StrongDual 𝕜 E) (y : F) (x : E) :
    InjectiveTensorProduct.toCLMLinear 𝕜 E F
        (InjectiveTensorProduct.tmul 𝕜 (StrongDual 𝕜 E) F φ y) x =
      φ x • y := rfl

/-- Every tensor `u : InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F` maps to a finite-rank continuous
linear operator `E →L[𝕜] F`. -/
theorem InjectiveTensorProduct.hasFiniteRange_toCLMLinear
    (u : InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F) :
    (InjectiveTensorProduct.toCLMLinear 𝕜 E F u).toLinearMap.HasFiniteRange := by
  classical
  rcases u with ⟨z⟩
  induction z with
  | tmul φ y =>
    have hfac :
        (InjectiveTensorProduct.toCLMLinear 𝕜 E F ⟨φ ⊗ₜ[𝕜] y⟩).toLinearMap =
          (ContinuousLinearMap.toSpanSingleton 𝕜 y).toLinearMap.comp φ.toLinearMap := by
      ext x
      simp
    rw [hfac]
    exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
  | add z₁ z₂ hz₁ hz₂ =>
    change (InjectiveTensorProduct.toCLMLinear 𝕜 E F (⟨z₁⟩ + ⟨z₂⟩)).toLinearMap.HasFiniteRange
    rw [map_add, ContinuousLinearMap.toLinearMap_add]
    exact hz₁.add hz₂

/-- `InjectiveTensorProduct.toCLMLinear 𝕜 E F` is injective on the algebraic tensor product. -/
theorem InjectiveTensorProduct.toCLMLinear_injective :
    Function.Injective (InjectiveTensorProduct.toCLMLinear 𝕜 E F) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  let b := Module.Basis.ofVectorSpace 𝕜 F
  let c := TensorProduct.equivFinsuppOfBasisRight b u.toTensorProduct
  have hu_eq : u.toTensorProduct = c.sum fun i φ ↦ φ ⊗ₜ[𝕜] b i := by
    simpa only [TensorProduct.equivFinsuppOfBasisRight_symm_apply] using
      ((TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply u.toTensorProduct).symm
  have hsum_eval : ∀ x : E,
      (InjectiveTensorProduct.toCLMLinear 𝕜 E F u) x = c.sum fun i φ ↦ φ x • b i := fun x ↦ by
    have hmk : u = c.sum fun i φ ↦ InjectiveTensorProduct.tmul 𝕜 (StrongDual 𝕜 E) F φ (b i) := by
      apply InjectiveTensorProduct.ext
      rw [hu_eq]
      change _ = (InjectiveTensorProduct.equiv 𝕜 (StrongDual 𝕜 E) F).toLinearMap
        (c.sum fun i φ ↦ InjectiveTensorProduct.tmul 𝕜 (StrongDual 𝕜 E) F φ (b i))
      rw [map_finsuppSum]
      rfl
    rw [hmk, map_finsuppSum]
    simp only [Finsupp.sum, sum_apply, InjectiveTensorProduct.toCLMLinear_tmul,
      ContinuousLinearMap.smulRight_apply]
  have hc0 : c = 0 := by
    refine Finsupp.ext fun i ↦ ContinuousLinearMap.ext fun x ↦ ?_
    have hlin : Finsupp.linearCombination 𝕜 b
        (c.mapRange (fun φ : StrongDual 𝕜 E ↦ φ x) (by simp)) = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
      simp only [← hsum_eval x, hu, zero_apply]
    have hmap0 := (linearIndependent_iff.1 b.linearIndependent) _ hlin
    simpa using DFunLike.congr_fun hmap0 i
  apply InjectiveTensorProduct.ext
  rw [hu_eq, hc0, Finsupp.sum_zero_index]
  rfl

end LinearMapAndIsometry

end LocallyConvex

section ExactCrossSeminormIsometry

variable (𝕜 E F : Type*) [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]

omit [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] in
private lemma contractStrongDual_toPre_comm_eq
    {B : Set E} (hB : IsVonNBounded 𝕜 B) {q : Seminorm 𝕜 F}
    (z : StrongDual 𝕜 E ⊗[𝕜] F) (Ψ : StrongDual 𝕜 q.Pre) :
    let p := StrongDual.boundedSupSeminorm 𝕜 E hB
    let φΨ : StrongDual 𝕜 E := TensorProduct.rid 𝕜 (StrongDual 𝕜 E)
      ((Ψ.toLinearMap.comp q.toPre.toLinearMap).lTensor (StrongDual 𝕜 E) z)
    p.toPre φΨ =
      TensorProduct.contractStrongDual 𝕜 q.Pre p.Pre
        (TensorProduct.comm 𝕜 p.Pre q.Pre (TensorProduct.congr p.toPre q.toPre z)) Ψ := by
  intro p φΨ
  induction z with
  | tmul φ y =>
    change p.toPre (TensorProduct.rid 𝕜 (StrongDual 𝕜 E)
        (φ ⊗ₜ[𝕜] Ψ (q.toPre y))) = _
    simp [TensorProduct.contractStrongDual_tmul]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [φΨ, map_add, add_apply, hz₁, hz₂]

private lemma phiPsi_apply_eq
    {q : Seminorm 𝕜 F} (z : StrongDual 𝕜 E ⊗[𝕜] F) (Ψ : StrongDual 𝕜 q.Pre) (x : E) :
    (TensorProduct.rid 𝕜 (StrongDual 𝕜 E)
      ((Ψ.toLinearMap.comp q.toPre.toLinearMap).lTensor (StrongDual 𝕜 E) z)) x =
      Ψ (q.toPre ((LocallyConvex.InjectiveTensorProduct.toCLMLinear 𝕜 E F ⟨z⟩) x)) := by
  induction z with
  | tmul φ y =>
    simp [map_smul, mul_comm]
  | add z₁ z₂ hz₁ hz₂ =>
    have hmk :
        (⟨z₁ + z₂⟩ : LocallyConvex.InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F) = ⟨z₁⟩ + ⟨z₂⟩ :=
      rfl
    rw [map_add, map_add, add_apply, hmk, map_add, add_apply, map_add, map_add, hz₁, hz₂]

/-- **Exact cross-norm isometry**: for every von Neumann bounded `B ⊆ E`, continuous seminorm `q`
on `F`, and tensor `u : InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F`, the bounded-convergence
supremum seminorm of `toCLMLinear u` equals the injective cross-seminorm of `u` with respect to
`StrongDual.boundedSupSeminorm 𝕜 E hB` and `q`. -/
theorem ContinuousLinearMap.boundedSupSeminorm_toCLMLinear_eq
    {B : Set E} (hB : IsVonNBounded 𝕜 B) {q : Seminorm 𝕜 F} (hq : Continuous q)
    (u : LocallyConvex.InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F) :
    ContinuousLinearMap.boundedSupSeminorm 𝕜 E F hB hq
        (LocallyConvex.InjectiveTensorProduct.toCLMLinear 𝕜 E F u) =
      LocallyConvex.InjectiveTensorProduct.seminorm (StrongDual.boundedSupSeminorm 𝕜 E hB) q u := by
  let p := StrongDual.boundedSupSeminorm 𝕜 E hB
  let T := LocallyConvex.InjectiveTensorProduct.toCLMLinear 𝕜 E F u
  let z₀ := TensorProduct.congr p.toPre q.toPre u.toTensorProduct
  change boundedSupSeminorm 𝕜 E F hB hq T = TensorProduct.injectiveSeminorm 𝕜 p.Pre q.Pre z₀
  refine le_antisymm ?_ ?_
  · refine (boundedSupSeminorm_le_iff 𝕜 E F hB hq (apply_nonneg _ z₀)).2 fun x hx ↦ ?_
    let evxLM : p.Pre →ₗ[𝕜] 𝕜 :=
      { toFun := fun v ↦ p.ofPre v x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let evx : p.Pre →L[𝕜] 𝕜 := evxLM.mkContinuous 1 fun v ↦ by
      rw [one_mul]
      exact StrongDual.apply_le_boundedSupSeminorm 𝕜 E hB v.toCarrier hx
    have hevx_norm : ‖evx‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hcon : TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre z₀ evx = q.toPre (T x) := by
      rcases u with ⟨z⟩
      change TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre
          (TensorProduct.congr p.toPre q.toPre z) evx =
        q.toPre ((LocallyConvex.InjectiveTensorProduct.toCLMLinear 𝕜 E F ⟨z⟩) x)
      induction z with
      | tmul φ y =>
        simp only [TensorProduct.congr_tmul, TensorProduct.contractStrongDual_tmul, evx,
          LinearMap.mkContinuous_apply, LocallyConvex.InjectiveTensorProduct.toCLMLinear_mk_tmul,
          ContinuousLinearMap.smulRight_apply, map_smul]
        rfl
      | add z₁ z₂ hz₁ hz₂ =>
        have hmk : (⟨z₁ + z₂⟩ : LocallyConvex.InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F) =
            ⟨z₁⟩ + ⟨z₂⟩ := rfl
        rw [map_add, map_add, add_apply, hmk, map_add, add_apply, map_add, hz₁, hz₂]
    calc
      q (T x) = ‖q.toPre (T x)‖ := (q.norm_toPre (T x)).symm
      _ = ‖TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre z₀ evx‖ := by rw [hcon]
      _ ≤ TensorProduct.injectiveSeminorm 𝕜 p.Pre q.Pre z₀ * ‖evx‖ :=
          TensorProduct.norm_contractStrongDual_apply_le z₀ evx
      _ ≤ TensorProduct.injectiveSeminorm 𝕜 p.Pre q.Pre z₀ * 1 := by gcongr
      _ = TensorProduct.injectiveSeminorm 𝕜 p.Pre q.Pre z₀ := mul_one _
  · refine (TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one
        (apply_nonneg _ T)).2 fun Φ Ψ hΦ hΨ ↦ ?_
    let φΨ : StrongDual 𝕜 E := TensorProduct.rid 𝕜 (StrongDual 𝕜 E)
      ((Ψ.toLinearMap.comp q.toPre.toLinearMap).lTensor (StrongDual 𝕜 E) u.toTensorProduct)
    have hcomm : Ψ (TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre z₀ Φ) = Φ (p.toPre φΨ) := by
      rw [← TensorProduct.apply_contractStrongDual_comm z₀ Φ Ψ,
        contractStrongDual_toPre_comm_eq 𝕜 E F hB u.toTensorProduct Ψ]
    have hp_le : p φΨ ≤ boundedSupSeminorm 𝕜 E F hB hq T := by
      refine (StrongDual.boundedSupSeminorm_le_iff 𝕜 E hB (apply_nonneg _ T)).2 fun x hx ↦ ?_
      rw [phiPsi_apply_eq 𝕜 E F u.toTensorProduct Ψ x]
      calc
        ‖Ψ (q.toPre (T x))‖ ≤ ‖Ψ‖ * ‖q.toPre (T x)‖ := Ψ.le_opNorm _
        _ ≤ 1 * q (T x) := by
          rw [q.norm_toPre]
          exact mul_le_mul_of_nonneg_right hΨ (apply_nonneg q (T x))
        _ = q (T x) := one_mul _
        _ ≤ boundedSupSeminorm 𝕜 E F hB hq T :=
          apply_le_boundedSupSeminorm 𝕜 E F hB hq T hx
    calc
      ‖Ψ (TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre z₀ Φ)‖
          = ‖Φ (p.toPre φΨ)‖ := by rw [hcomm]
      _ ≤ ‖Φ‖ * ‖p.toPre φΨ‖ := Φ.le_opNorm _
      _ ≤ 1 * p φΨ := by
          rw [p.norm_toPre]
          exact mul_le_mul_of_nonneg_right hΦ (apply_nonneg p φΨ)
      _ = p φΨ := one_mul _
      _ ≤ boundedSupSeminorm 𝕜 E F hB hq T := hp_le

end ExactCrossSeminormIsometry

namespace LocallyConvex

section ContinuousEmbedding

variable (𝕜 E F : Type*) [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F]

omit [ContinuousSMul 𝕜 F] in
private theorem withSeminorms_injectiveTensor_strongDual :
    WithSeminorms (fun Bq : {B : Set E // IsVonNBounded 𝕜 B} ×
        {q : Seminorm 𝕜 F // Continuous q} ↦
      InjectiveTensorProduct.seminorm
          (StrongDual.boundedSupSeminorm 𝕜 E Bq.1.property) Bq.2.val) := by
  refine (StrongDual.withSeminorms_boundedSupSeminorm 𝕜 E).injectiveTensorProduct
    (PolynormableSpace.withSeminorms 𝕜 F) (fun s ↦ ?_) (fun t ↦ ?_)
  · let B : Set E := ⋃ b ∈ s, b.val
    have hB : IsVonNBounded 𝕜 B :=
      (isVonNBounded_biUnion s.finite_toSet).2 fun b _ ↦ b.property
    refine ⟨⟨B, hB⟩, 1, fun φ ↦ ?_⟩
    rw [one_smul]
    refine Seminorm.finset_sup_apply_le (apply_nonneg _ φ) fun b hb ↦ ?_
    exact (StrongDual.boundedSupSeminorm_le_iff 𝕜 E b.property (apply_nonneg _ φ)).2 fun x hx ↦
      StrongDual.apply_le_boundedSupSeminorm 𝕜 E hB φ (mem_biUnion hb hx)
  · let q : Seminorm 𝕜 F := t.sup Subtype.val
    have hq : Continuous q := Seminorm.continuous_finsetSup fun a _ ↦ a.property
    exact ⟨⟨q, hq⟩, 1, fun y ↦ by rw [one_smul]⟩

/-- Canonical continuous linear map
`InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F →L[𝕜] (E →L[𝕜] F)` when `F` is polynormable over
`𝕜`. -/
noncomputable def InjectiveTensorProduct.toContinuousLinearMap :
    InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F →L[𝕜] (E →L[𝕜] F) where
  toLinearMap := InjectiveTensorProduct.toCLMLinear 𝕜 E F
  cont := by
    have hdom := withSeminorms_injectiveTensor_strongDual 𝕜 E F
    have hcod := ContinuousLinearMap.withSeminorms_boundedSupSeminorm 𝕜 E F
      (PolynormableSpace.withSeminorms 𝕜 F)
    refine WithSeminorms.continuous_of_isBounded hdom hcod _ fun Bq ↦ ?_
    refine ⟨{Bq}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact (ContinuousLinearMap.boundedSupSeminorm_toCLMLinear_eq 𝕜 E F Bq.1.property Bq.2.property
        u).le

variable {𝕜 E F}

@[grind =]
theorem InjectiveTensorProduct.toContinuousLinearMap_tmul (φ : StrongDual 𝕜 E) (y : F) :
    InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F
        (InjectiveTensorProduct.tmul 𝕜 (StrongDual 𝕜 E) F φ y) =
      φ.smulRight y := rfl

/-- `InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F` is injective. -/
theorem InjectiveTensorProduct.toContinuousLinearMap_injective :
    Function.Injective (InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) :=
  InjectiveTensorProduct.toCLMLinear_injective (𝕜 := 𝕜) (E := E) (F := F)

/-- `InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F` is topologically inducing. -/
theorem InjectiveTensorProduct.isInducing_toContinuousLinearMap :
    IsInducing (InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) := by
  have hdom := withSeminorms_injectiveTensor_strongDual 𝕜 E F
  have hcod := ContinuousLinearMap.withSeminorms_boundedSupSeminorm 𝕜 E F
    (PolynormableSpace.withSeminorms 𝕜 F)
  have hnhds : 𝓝 (0 : InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F) =
      Filter.comap (InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) (𝓝 (0 : E →L[𝕜] F)) := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hdom,
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hcod, Filter.comap_iInf]
    refine iInf_congr fun Bq ↦ ?_
    rw [Filter.comap_comap]
    congr 1
    ext u
    exact (ContinuousLinearMap.boundedSupSeminorm_toCLMLinear_eq 𝕜 E F Bq.1.property Bq.2.property
        u).symm
  exact IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 hnhds

/-- `InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F` is a topological embedding. -/
theorem InjectiveTensorProduct.isEmbedding_toContinuousLinearMap :
    IsEmbedding (InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) :=
  ⟨InjectiveTensorProduct.isInducing_toContinuousLinearMap,
    InjectiveTensorProduct.toContinuousLinearMap_injective⟩

/-- When `F` is Hausdorff, the range of `InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F`
consists precisely of the continuous linear maps with finite-dimensional range. -/
theorem InjectiveTensorProduct.mem_range_toContinuousLinearMap_iff [T2Space F] (T : E →L[𝕜] F) :
    T ∈ Set.range (InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) ↔
      T.toLinearMap.HasFiniteRange := by
  constructor
  · rintro ⟨u, rfl⟩
    exact InjectiveTensorProduct.hasFiniteRange_toCLMLinear u
  · intro hT
    have : Module.Finite 𝕜 (LinearMap.range T.toLinearMap) := Module.Finite.iff_fg.mpr hT
    let R := LinearMap.range T.toLinearMap
    let b := Module.finBasis 𝕜 R
    let coordCLM (i : Fin (Module.finrank 𝕜 R)) : R →L[𝕜] 𝕜 :=
      ⟨b.coord i, LinearMap.continuous_of_finiteDimensional (b.coord i)⟩
    let φ (i : Fin (Module.finrank 𝕜 R)) : StrongDual 𝕜 E :=
      (coordCLM i).comp (T.codRestrict R fun x ↦ ⟨x, rfl⟩)
    refine ⟨∑ i, InjectiveTensorProduct.tmul 𝕜 (StrongDual 𝕜 E) F (φ i) (b i : F), ?_⟩
    ext x
    rw [map_sum, sum_apply]
    have hterm : ∀ i,
        (InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F
          (InjectiveTensorProduct.tmul 𝕜 (StrongDual 𝕜 E) F (φ i) (b i : F))) x =
          (b.coord i (T.codRestrict R (fun y ↦ ⟨y, rfl⟩) x)) • (b i : F) := fun i ↦ rfl
    simp_rw [hterm]
    have hrepr := congrArg Subtype.val (b.sum_repr (T.codRestrict R (fun y ↦ ⟨y, rfl⟩) x))
    change _ = ((T.codRestrict R (fun y ↦ ⟨y, rfl⟩) x : R) : F)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Module.Basis.coord_apply] using hrepr

/-- Range identity for `InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F` when `F` is
Hausdorff. -/
theorem InjectiveTensorProduct.range_toContinuousLinearMap [T2Space F] :
    Set.range (InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) =
      {T : E →L[𝕜] F | T.toLinearMap.HasFiniteRange} := by
  ext T
  exact InjectiveTensorProduct.mem_range_toContinuousLinearMap_iff T

end ContinuousEmbedding

section UniformAndCompletedEmbedding

variable (𝕜 E F : Type*) [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
  [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F]

/-- `InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F` is a uniform embedding into `E →L[𝕜] F`. -/
theorem InjectiveTensorProduct.isUniformEmbedding_toContinuousLinearMap :
    IsUniformEmbedding (InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) :=
  ⟨AddMonoidHom.isUniformInducing_of_isInducing
      (f := (InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F).toAddMonoidHom)
      InjectiveTensorProduct.isInducing_toContinuousLinearMap,
    InjectiveTensorProduct.toContinuousLinearMap_injective⟩

variable [ContinuousSMul 𝕜 E] [T2Space F] [CompleteSpace (E →L[𝕜] F)]

/-- Canonical continuous linear extension
`CompletedInjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F →L[𝕜] (E →L[𝕜] F)`. -/
noncomputable def CompletedInjectiveTensorProduct.toContinuousLinearMap :
    CompletedInjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F →L[𝕜] (E →L[𝕜] F) :=
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  (InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F).fromCompletion

variable {𝕜 E F}

@[simp]
theorem CompletedInjectiveTensorProduct.toContinuousLinearMap_coe
    (u : InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F) :
    CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F
        (u : CompletedInjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F) =
      InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F u := by
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  exact ContinuousLinearMap.fromCompletion_apply_coe _ u

@[grind =]
theorem CompletedInjectiveTensorProduct.toContinuousLinearMap_tmul
    (φ : StrongDual 𝕜 E) (y : F) :
    CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F
        (CompletedInjectiveTensorProduct.tmul 𝕜 (StrongDual 𝕜 E) F φ y) =
      φ.smulRight y := by
  rw [CompletedInjectiveTensorProduct.tmul_apply,
    CompletedInjectiveTensorProduct.toContinuousLinearMap_coe,
    InjectiveTensorProduct.toContinuousLinearMap_tmul]

/-- `CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F` is a uniform embedding into
`E →L[𝕜] F`. -/
theorem CompletedInjectiveTensorProduct.isUniformEmbedding_toContinuousLinearMap :
    IsUniformEmbedding (CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) := by
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  have hcoe : (⇑(CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F)) =
      UniformSpace.Completion.extension (InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) :=
    ContinuousLinearMap.coe_fromCompletion _
  have h_ui : IsUniformInducing (CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) := by
    rw [hcoe]
    exact UniformSpace.Completion.isUniformInducing_extension
      (InjectiveTensorProduct.isUniformEmbedding_toContinuousLinearMap 𝕜 E F).isUniformInducing
  exact ⟨h_ui, h_ui.injective⟩

/-- The range of `CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F` is closed in
`E →L[𝕜] F`. -/
theorem CompletedInjectiveTensorProduct.isClosed_range_toContinuousLinearMap :
    IsClosed (Set.range (CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F)) :=
  (CompletedInjectiveTensorProduct.isUniformEmbedding_toContinuousLinearMap
    (𝕜 := 𝕜) (E := E) (F := F)).isUniformInducing.isComplete_range.isClosed

/-- The range of `CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F` equals the
bounded-convergence closure of the finite-rank continuous linear maps `E →L[𝕜] F`. -/
theorem CompletedInjectiveTensorProduct.range_toContinuousLinearMap_eq_closure_finiteRange :
    Set.range (CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) =
      closure {T : E →L[𝕜] F | T.toLinearMap.HasFiniteRange} := by
  refine Subset.antisymm ?_ ?_
  · rw [← InjectiveTensorProduct.range_toContinuousLinearMap (𝕜 := 𝕜) (E := E) (F := F)]
    have hcomp :
        (CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) ''
            Set.range ((↑) : InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F →
              CompletedInjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F) =
          Set.range (InjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) := by
      ext T
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
        CompletedInjectiveTensorProduct.toContinuousLinearMap_coe]
    have hsub : Set.range (CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) ⊆
        closure ((CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F) ''
          Set.range ((↑) : InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F →
            CompletedInjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F)) := by
      have hdom : (Set.univ : Set (CompletedInjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F)) ⊆
          closure (Set.range ((↑) : InjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F →
            CompletedInjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F)) := by
        rw [(UniformSpace.Completion.denseRange_coe).closure_range]
      rintro _ ⟨z, rfl⟩
      exact image_closure_subset_closure_image
        (CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F).continuous
        (Set.mem_image_of_mem _ (hdom trivial))
    rwa [hcomp] at hsub
  · refine closure_minimal ?_
      (CompletedInjectiveTensorProduct.isClosed_range_toContinuousLinearMap
        (𝕜 := 𝕜) (E := E) (F := F))
    rw [← InjectiveTensorProduct.range_toContinuousLinearMap (𝕜 := 𝕜) (E := E) (F := F)]
    rintro _ ⟨u, rfl⟩
    exact ⟨u, CompletedInjectiveTensorProduct.toContinuousLinearMap_coe u⟩

/-- Whenever finite-rank continuous linear maps are dense in `E →L[𝕜] F`,
`CompletedInjectiveTensorProduct.toContinuousLinearMap` is a continuous linear equivalence
`CompletedInjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] (E →L[𝕜] F)`. -/
noncomputable def CompletedInjectiveTensorProduct.equivCLMOfDenseFiniteRange
    (hdense : closure {T : E →L[𝕜] F | T.toLinearMap.HasFiniteRange} = Set.univ) :
    CompletedInjectiveTensorProduct 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] (E →L[𝕜] F) :=
  let f := CompletedInjectiveTensorProduct.toContinuousLinearMap 𝕜 E F
  have hsurj : Function.Surjective f := fun T ↦ by
    have hmem : T ∈ Set.range f := by
      rw [CompletedInjectiveTensorProduct.range_toContinuousLinearMap_eq_closure_finiteRange,
        hdense]
      trivial
    exact hmem
  have hemb := CompletedInjectiveTensorProduct.isUniformEmbedding_toContinuousLinearMap
    (𝕜 := 𝕜) (E := E) (F := F)
  let e := Equiv.ofBijective f ⟨hemb.injective, hsurj⟩
  { toLinearMap := f.toLinearMap
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    continuous_toFun := f.continuous
    continuous_invFun := hemb.isInducing.continuous_iff.mpr (by
      have hid : (f ∘ e.symm) = id := funext fun T ↦ e.apply_symm_apply T
      rw [hid]
      exact continuous_id) }

@[grind =]
theorem CompletedInjectiveTensorProduct.equivCLMOfDenseFiniteRange_tmul
    (hdense : closure {T : E →L[𝕜] F | T.toLinearMap.HasFiniteRange} = Set.univ)
    (φ : StrongDual 𝕜 E) (y : F) :
    CompletedInjectiveTensorProduct.equivCLMOfDenseFiniteRange hdense
        (CompletedInjectiveTensorProduct.tmul 𝕜 (StrongDual 𝕜 E) F φ y) =
      φ.smulRight y :=
  CompletedInjectiveTensorProduct.toContinuousLinearMap_tmul φ y

end UniformAndCompletedEmbedding

end LocallyConvex

end InjectiveEmbedding

/-! ### 2. Locally convex approximation property and finite-rank density for nuclear spaces -/

section ApproximationProperty

namespace LocallyConvex

/-- **Locally convex approximation property**: `E` has the approximation property if the identity
operator on `E` can be approximated uniformly on every compact set by finite-rank continuous
linear operators (`HasFiniteRange`). -/
def HasCompactApproximationProperty (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] : Prop :=
  ∀ (K : Set E), IsCompact K → ∀ V ∈ 𝓝 (0 : E),
    ∃ T : E →L[𝕜] E, T.toLinearMap.HasFiniteRange ∧ ∀ x ∈ K, T x - x ∈ V

/-- Definitional unfolding of `LocallyConvex.HasCompactApproximationProperty`. -/
theorem hasCompactApproximationProperty_def (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    HasCompactApproximationProperty 𝕜 E =
      (∀ (K : Set E), IsCompact K → ∀ V ∈ 𝓝 (0 : E),
        ∃ T : E →L[𝕜] E, T.toLinearMap.HasFiniteRange ∧ ∀ x ∈ K, T x - x ∈ V) := rfl

/-- Characterization of `LocallyConvex.HasCompactApproximationProperty`. -/
@[simp, grind =]
theorem hasCompactApproximationProperty_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    HasCompactApproximationProperty 𝕜 E ↔
      ∀ (K : Set E), IsCompact K → ∀ V ∈ 𝓝 (0 : E),
        ∃ T : E →L[𝕜] E, T.toLinearMap.HasFiniteRange ∧ ∀ x ∈ K, T x - x ∈ V := Iff.rfl

/-- `E` has the locally convex approximation property if and only if `id_E` belongs to the closure
of finite-rank operators in the compact-convergence topology `E →L_c[𝕜] E`. -/
theorem hasCompactApproximationProperty_iff_mem_closure {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E] :
    HasCompactApproximationProperty 𝕜 E ↔
      ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) E {S : Set E | IsCompact S}
          (ContinuousLinearMap.id 𝕜 E) ∈
        closure {T : E →L_c[𝕜] E | T.toLinearMap.HasFiniteRange} := by
  rw [hasCompactApproximationProperty_iff, mem_closure_iff_nhds_zero]
  constructor
  · intro h U hU
    obtain ⟨⟨K, V⟩, ⟨hK, hV⟩, hsub⟩ :=
      CompactConvergenceCLM.hasBasis_nhds_zero.mem_iff.1 hU
    obtain ⟨T, hT_fin, hT_approx⟩ := h K hK V hV
    exact ⟨ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) E _ T,
      hT_fin, hsub hT_approx⟩
  · intro h K hK V hV
    obtain ⟨T, hT_fin, hT_approx⟩ := h {f : E →L_c[𝕜] E | ∀ x ∈ K, f x ∈ V}
      (CompactConvergenceCLM.hasBasis_nhds_zero.mem_iff.2 ⟨(K, V), ⟨hK, hV⟩, subset_rfl⟩)
    exact ⟨(ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) E _).symm T,
      hT_fin, hT_approx⟩

/-- On a normed space, `LocallyConvex.HasCompactApproximationProperty` agrees with
`TauCeti.HasApproximationProperty`. -/
theorem hasCompactApproximationProperty_iff_tauCeti {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasCompactApproximationProperty 𝕜 E ↔ TauCeti.HasApproximationProperty 𝕜 E := by
  rw [hasCompactApproximationProperty_iff, TauCeti.hasApproximationProperty_iff]
  constructor
  · intro h K hK ε hε
    obtain ⟨T, hT, happrox⟩ := h K hK (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
    exact ⟨T, hT, fun x hx ↦ by simpa [Metric.mem_ball, dist_zero_right] using happrox x hx⟩
  · intro h K hK V hV
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨T, hT, happrox⟩ := h K hK ε hε_pos
    exact ⟨T, hT, fun x hx ↦ hε (by simpa [Metric.mem_ball, dist_zero_right] using happrox x hx)⟩

end LocallyConvex

end ApproximationProperty

section NuclearFiniteRankApprox

/-- **Bounded finite-rank approximation in nuclear spaces**: in any nuclear space `E` over
`[RCLike 𝕜]`, for every continuous seminorm `p`, every von Neumann bounded set `B ⊆ E`, and every
`ε > 0`, there is a finite-rank operator `T : E →L[𝕜] E` with `p (T x - x) < ε` for all `x ∈ B`.
-/
theorem IsNuclearSpace.exists_finiteRange_sub_lt_of_isVonNBounded
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [hE : IsNuclearSpace 𝕜 E]
    {p : Seminorm 𝕜 E} (hp : Continuous p) {B : Set E} (hB : IsVonNBounded 𝕜 B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : E →L[𝕜] E, T.toLinearMap.HasFiniteRange ∧ ∀ x ∈ B, p (T x - x) < ε := by
  obtain ⟨q, hq_cont, hpq, hnuc⟩ := hE.exists_le_mem_nuclearOperators p hp
  obtain ⟨φ, y, hsum, hJ_sum⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.1 hnuc
  obtain ⟨M₀, hM₀⟩ := q.isBornivorous_of_continuous hq_cont B hB
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  have hB_le : ∀ x ∈ B, q x ≤ M := fun x hx ↦
    (hM₀ (mem_image_of_mem q hx)).trans (le_max_right 1 M₀)
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖φ n‖ * ‖y n‖) atTop
      (𝓝 (∑' n : ℕ, ‖φ n‖ * ‖y n‖)) := hsum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / (3 * M)) (by positivity)
  have htail_lt : ∑' n : ℕ, ‖φ (n + N)‖ * ‖y (n + N)‖ < ε / (3 * M) := by
    have hsplit := hsum.sum_add_tsum_nat_add N
    have hsum_nn : ∑ n ∈ Finset.range N, ‖φ n‖ * ‖y n‖ ≤ ∑' n : ℕ, ‖φ n‖ * ‖y n‖ :=
      hsum.sum_le_tsum _ fun _ _ ↦ by positivity
    have hdist : |∑ n ∈ Finset.range N, ‖φ n‖ * ‖y n‖ - ∑' n : ℕ, ‖φ n‖ * ‖y n‖| < ε / (3 * M) :=
      by simpa [Real.dist_eq] using hN N le_rfl
    have hsub : (∑' n : ℕ, ‖φ n‖ * ‖y n‖) - ∑ n ∈ Finset.range N, ‖φ n‖ * ‖y n‖ < ε / (3 * M) := by
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsum_nn)] at hdist
    linarith [hsplit]
  have happrox_y : ∀ n : ℕ, ∃ z : E,
      ‖p.toLocalCompletion z - y n‖ < ε / (3 * ((N : ℝ) + 1) * M * (‖φ n‖ + 1)) := fun n ↦ by
    have hy_mem : y n ∈ closure (Set.range p.toLocalCompletion) := by
      rw [p.denseRange_toLocalCompletion.closure_range]
      exact Set.mem_univ _
    obtain ⟨_, ⟨z, rfl⟩, hzw⟩ := Metric.mem_closure_iff.1 hy_mem
      (ε / (3 * ((N : ℝ) + 1) * M * (‖φ n‖ + 1))) (by positivity)
    exact ⟨z, by rwa [dist_eq_norm, norm_sub_rev] at hzw⟩
  choose z hz using happrox_y
  let toQ : E →L[𝕜] q.LocalCompletion :=
    ⟨q.toLocalCompletion, Seminorm.continuous_toLocalCompletion hq_cont⟩
  let ψ : ℕ → StrongDual 𝕜 E := fun n ↦ (φ n).comp toQ
  let T : E →L[𝕜] E := ∑ n ∈ Finset.range N, (ψ n).smulRight (z n)
  have hT_fin : T.toLinearMap.HasFiniteRange := by
    have hterm : ∀ n : ℕ,
        ((ψ n).smulRight (z n) : E →L[𝕜] E).toLinearMap.HasFiniteRange := fun n ↦ by
      have hfac : ((ψ n).smulRight (z n) : E →L[𝕜] E).toLinearMap =
          (ContinuousLinearMap.toSpanSingleton 𝕜 (z n)).toLinearMap.comp (ψ n).toLinearMap := by
        ext x; simp
      rw [hfac]
      exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
    clear hz htail_lt hN htend hB_le hM₀ hsum hJ_sum
    dsimp only [T]
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ContinuousLinearMap.toLinearMap_add]
      exact ih.add (hterm N)
  refine ⟨T, hT_fin, fun x hxB ↦ ?_⟩
  rw [← Seminorm.norm_toLocalCompletion p (T x - x), map_sub]
  have hTx : p.toLocalCompletion (T x) =
      ∑ n ∈ Finset.range N, (φ n (q.toLocalCompletion x)) • p.toLocalCompletion (z n) := by
    simp only [T, sum_apply, ContinuousLinearMap.smulRight_apply, map_sum,
      map_smul, ψ, ContinuousLinearMap.comp_apply, toQ, ContinuousLinearMap.coe_mk']
  have hJx : p.toLocalCompletion x = Seminorm.localLinkingOfLe hpq (q.toLocalCompletion x) :=
    (Seminorm.localLinkingOfLe_apply_toLocalCompletion hpq x).symm
  have hseries := hJ_sum (q.toLocalCompletion x)
  have hsumm_x : Summable fun n ↦ φ n (q.toLocalCompletion x) • y n := hseries.summable
  have hsplit_x := hsumm_x.sum_add_tsum_nat_add N
  rw [hseries.tsum_eq] at hsplit_x
  rw [hTx, hJx, ← hsplit_x]
  have hdiff :
      (∑ n ∈ Finset.range N, (φ n (q.toLocalCompletion x)) • p.toLocalCompletion (z n)) -
        ((∑ n ∈ Finset.range N, (φ n (q.toLocalCompletion x)) • y n) +
          ∑' n : ℕ, (φ (n + N) (q.toLocalCompletion x)) • y (n + N)) =
        (∑ n ∈ Finset.range N, (φ n (q.toLocalCompletion x)) • (p.toLocalCompletion (z n) - y n)) -
          ∑' n : ℕ, (φ (n + N) (q.toLocalCompletion x)) • y (n + N) := by
    rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
    simp_rw [smul_sub]
  rw [hdiff]
  have hφ_le : ∀ n, ‖φ n (q.toLocalCompletion x)‖ ≤ ‖φ n‖ * M := fun n ↦
    ((φ n).le_opNorm _).trans (by
      rw [Seminorm.norm_toLocalCompletion]
      exact mul_le_mul_of_nonneg_left (hB_le x hxB) (norm_nonneg _))
  have h1 : ‖∑ n ∈ Finset.range N, (φ n (q.toLocalCompletion x)) •
      (p.toLocalCompletion (z n) - y n)‖ ≤ ε / 3 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ n ∈ Finset.range N,
        ‖(φ n (q.toLocalCompletion x)) • (p.toLocalCompletion (z n) - y n)‖ ≤
          (ε / 3) / ((N : ℝ) + 1) := fun n _ ↦ by
      rw [norm_smul]
      have hden_pos : 0 < 3 * ((N : ℝ) + 1) * M * (‖φ n‖ + 1) := by positivity
      calc
        ‖φ n (q.toLocalCompletion x)‖ * ‖p.toLocalCompletion (z n) - y n‖
            ≤ (‖φ n‖ * M) * (ε / (3 * ((N : ℝ) + 1) * M * (‖φ n‖ + 1))) :=
              mul_le_mul (hφ_le n) (hz n).le (norm_nonneg _) (by positivity)
        _ = (ε / 3) / ((N : ℝ) + 1) * (‖φ n‖ / (‖φ n‖ + 1)) := by
              have hM_ne : M ≠ 0 := hM_pos.ne'
              have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
              have hφ1_ne : ‖φ n‖ + 1 ≠ 0 := by positivity
              field_simp [hM_ne, hN1_ne, hφ1_ne]
        _ ≤ (ε / 3) / ((N : ℝ) + 1) * 1 := by
              gcongr
              rw [div_le_one (by positivity)]
              linarith
        _ = (ε / 3) / ((N : ℝ) + 1) := mul_one _
    calc
      ∑ n ∈ Finset.range N, ‖(φ n (q.toLocalCompletion x)) • (p.toLocalCompletion (z n) - y n)‖
          ≤ ∑ _n ∈ Finset.range N, (ε / 3) / ((N : ℝ) + 1) := Finset.sum_le_sum hterm_le
      _ = (N : ℝ) * ((ε / 3) / ((N : ℝ) + 1)) := by simp
      _ = (ε / 3) * ((N : ℝ) / ((N : ℝ) + 1)) := by ring
      _ ≤ (ε / 3) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = ε / 3 := mul_one _
  have htail_summ : Summable fun n : ℕ ↦ ‖φ (n + N)‖ * ‖y (n + N)‖ :=
    (summable_nat_add_iff N).2 hsum
  have h2_summ : Summable fun n : ℕ ↦ ‖(φ (n + N) (q.toLocalCompletion x)) • y (n + N)‖ :=
    (htail_summ.mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_smul]
      calc
        ‖φ (n + N) (q.toLocalCompletion x)‖ * ‖y (n + N)‖
            ≤ (‖φ (n + N)‖ * M) * ‖y (n + N)‖ :=
              mul_le_mul_of_nonneg_right (hφ_le (n + N)) (norm_nonneg _)
        _ = M * (‖φ (n + N)‖ * ‖y (n + N)‖) := by ring
  have h2 : ‖∑' n : ℕ, (φ (n + N) (q.toLocalCompletion x)) • y (n + N)‖ < ε / 3 := by
    calc
      ‖∑' n : ℕ, (φ (n + N) (q.toLocalCompletion x)) • y (n + N)‖
          ≤ ∑' n : ℕ, ‖(φ (n + N) (q.toLocalCompletion x)) • y (n + N)‖ :=
            norm_tsum_le_tsum_norm h2_summ
      _ ≤ ∑' n : ℕ, M * (‖φ (n + N)‖ * ‖y (n + N)‖) := by
            refine h2_summ.tsum_le_tsum (fun n ↦ ?_) (htail_summ.mul_left M)
            rw [norm_smul]
            calc
              ‖φ (n + N) (q.toLocalCompletion x)‖ * ‖y (n + N)‖
                  ≤ (‖φ (n + N)‖ * M) * ‖y (n + N)‖ :=
                    mul_le_mul_of_nonneg_right (hφ_le (n + N)) (norm_nonneg _)
              _ = M * (‖φ (n + N)‖ * ‖y (n + N)‖) := by ring
      _ = M * ∑' n : ℕ, ‖φ (n + N)‖ * ‖y (n + N)‖ := tsum_mul_left
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left htail_lt hM_pos
      _ = ε / 3 := by field_simp [hM_pos.ne']
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- Every nuclear polynormable space satisfies `LocallyConvex.HasCompactApproximationProperty`. -/
theorem IsNuclearSpace.hasCompactApproximationProperty {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E]
    [IsNuclearSpace 𝕜 E] :
    LocallyConvex.HasCompactApproximationProperty 𝕜 E := by
  intro K hK V hV
  obtain ⟨p, hp_cont, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.1 hV
  obtain ⟨T, hT_fin, hT_approx⟩ := IsNuclearSpace.exists_finiteRange_sub_lt_of_isVonNBounded
    hp_cont (hK.isVonNBounded 𝕜) one_pos
  exact ⟨T, hT_fin, fun x hx ↦ hp_sub (by simpa [Seminorm.mem_ball_zero] using hT_approx x hx)⟩

/-- Whenever `E` has the locally convex approximation property, every continuous linear operator
`T : E →L[𝕜] F` lies in the closure of the finite-rank operators in the compact-convergence
topology `E →L_c[𝕜] F`. -/
theorem ContinuousLinearMap.mem_closure_finiteRange_of_hasCompactApproximationProperty
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul 𝕜 F]
    (hE : LocallyConvex.HasCompactApproximationProperty 𝕜 E) (T : E →L[𝕜] F) :
    ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) F {S : Set E | IsCompact S} T ∈
      closure {R : E →L_c[𝕜] F | R.toLinearMap.HasFiniteRange} := by
  rw [mem_closure_iff_nhds_zero]
  intro U hU
  obtain ⟨⟨K, W⟩, ⟨hK, hW⟩, hsub⟩ :=
    CompactConvergenceCLM.hasBasis_nhds_zero.mem_iff.1 hU
  have hTW : T ⁻¹' W ∈ 𝓝 (0 : E) := T.continuous.continuousAt (by simpa using hW)
  obtain ⟨S, hS_fin, hS_approx⟩ := hE K hK (T ⁻¹' W) hTW
  let R : E →L[𝕜] F := T.comp S
  refine ⟨ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) F _ R,
    hS_fin.comp_left T.toLinearMap, hsub ?_⟩
  intro x hx
  change T (S x) - T x ∈ W
  rw [← map_sub]
  exact hS_approx x hx

private theorem closure_finiteRange_clm_of_forall {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [PolynormableSpace 𝕜 F]
    (happrox : ∀ (T : E →L[𝕜] F) {B : Set E} (_ : IsVonNBounded 𝕜 B)
      {q : Seminorm 𝕜 F} (_ : Continuous q),
      ∃ R : E →L[𝕜] F, R.toLinearMap.HasFiniteRange ∧ ∀ x ∈ B, q (R x - T x) < 1) :
    closure {T : E →L[𝕜] F | T.toLinearMap.HasFiniteRange} = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro T
  rw [mem_closure_iff_nhds_zero]
  intro U hU
  obtain ⟨⟨B, q⟩, ⟨hB, hq_cont⟩, hsub⟩ :=
    (ContinuousLinearMap.hasBasis_nhds_zero_of_basis
      (PolynormableSpace.hasBasis_zero_ball 𝕜 F)).mem_iff.1 hU
  obtain ⟨R, hR_fin, hR_approx⟩ := happrox T hB hq_cont
  exact ⟨R, hR_fin, hsub fun x hx ↦ (Seminorm.mem_ball_zero _).2 (hR_approx x hx)⟩

/-- If `E` is nuclear and `F` is polynormable over `[RCLike 𝕜]`, finite-rank continuous linear maps
are dense in `E →L[𝕜] F`. -/
theorem IsNuclearSpace.closure_finiteRange_clm_left {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [IsNuclearSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [PolynormableSpace 𝕜 F] :
    closure {T : E →L[𝕜] F | T.toLinearMap.HasFiniteRange} = Set.univ := by
  refine closure_finiteRange_clm_of_forall fun T {B} hB {q} hq_cont ↦ ?_
  let p : Seminorm 𝕜 E := q.comp T.toLinearMap
  have hp_cont : Continuous p := hq_cont.comp T.continuous
  obtain ⟨S, hS_fin, hS_approx⟩ :=
    IsNuclearSpace.exists_finiteRange_sub_lt_of_isVonNBounded hp_cont hB one_pos
  refine ⟨T.comp S, hS_fin.comp_left T.toLinearMap, fun x hx ↦ ?_⟩
  change q (T (S x) - T x) < 1
  rw [← map_sub]
  exact hS_approx x hx

/-- If `F` is nuclear and polynormable over `[RCLike 𝕜]`, finite-rank continuous linear maps are
dense in `E →L[𝕜] F`. -/
theorem IsNuclearSpace.closure_finiteRange_clm_right {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F] [IsNuclearSpace 𝕜 F] :
    closure {T : E →L[𝕜] F | T.toLinearMap.HasFiniteRange} = Set.univ := by
  refine closure_finiteRange_clm_of_forall fun T {B} hB {q} hq_cont ↦ ?_
  obtain ⟨S, hS_fin, hS_approx⟩ :=
    IsNuclearSpace.exists_finiteRange_sub_lt_of_isVonNBounded hq_cont (hB.image T) one_pos
  exact ⟨S.comp T, hS_fin.comp_right T.toLinearMap, fun x hx ↦ hS_approx (T x) ⟨x, hx, rfl⟩⟩

/-- If `E` is a Hausdorff barrelled Montel space whose strong dual `StrongDual 𝕜 E` is nuclear, and
`F` is polynormable over `[RCLike 𝕜]`, then finite-rank continuous linear maps are dense in
`E →L[𝕜] F`. -/
theorem IsNuclearSpace.closure_finiteRange_clm_of_strongDual {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T2Space E] [BarrelledSpace 𝕜 E] [MontelSpace 𝕜 E]
    [IsNuclearSpace 𝕜 (StrongDual 𝕜 E)]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [PolynormableSpace 𝕜 F] :
    closure {T : E →L[𝕜] F | T.toLinearMap.HasFiniteRange} = Set.univ := by
  refine closure_finiteRange_clm_of_forall fun T {B} hB {q} hq_cont ↦ ?_
  let V : Set F := q.closedBall 0 1
  have hV : V ∈ 𝓝 (0 : F) := Filter.mem_of_superset (q.ball_mem_nhds hq_cont one_pos)
    (q.ball_subset_closedBall 0 1)
  have hU_mem : T ⁻¹' V ∈ 𝓝 (0 : E) := T.continuous.continuousAt (by simpa using hV)
  let H : Set (StrongDual 𝕜 E) := StrongDual.polar 𝕜 (T ⁻¹' V)
  have hH_bdd : IsVonNBounded 𝕜 H := StrongDual.isVonNBounded_polar hU_mem
  let pB : Seminorm 𝕜 (StrongDual 𝕜 E) := StrongDual.boundedSupSeminorm 𝕜 E hB
  have hpB_cont : Continuous pB := StrongDual.continuous_boundedSupSeminorm 𝕜 E hB
  obtain ⟨S', hS'_fin, hS'_approx⟩ :=
    IsNuclearSpace.exists_finiteRange_sub_lt_of_isVonNBounded hpB_cont hH_bdd
      (by norm_num : (0 : ℝ) < 1 / 2)
  let J := MontelSpace.doubleDualCLE 𝕜 E
  let preS' : (StrongDual 𝕜 E →L[𝕜] 𝕜) →L[𝕜] (StrongDual 𝕜 E →L[𝕜] 𝕜) :=
    ContinuousLinearMap.precomp 𝕜 S'
  let S : E →L[𝕜] E :=
    J.symm.toContinuousLinearMap.comp (preS'.comp J.toContinuousLinearMap)
  have hS_fin : S.toLinearMap.HasFiniteRange := by
    let K := LinearMap.range S'.toLinearMap
    have : Module.Finite 𝕜 K := Module.Finite.iff_fg.mpr hS'_fin
    let coeLM : StrongDual 𝕜 K →ₗ[𝕜] (K →ₗ[𝕜] 𝕜) :=
      { toFun := ContinuousLinearMap.toLinearMap
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have : FiniteDimensional 𝕜 (StrongDual 𝕜 K) :=
      FiniteDimensional.of_injective coeLM ContinuousLinearMap.coe_injective
    let S'₀ : StrongDual 𝕜 E →L[𝕜] K := S'.codRestrict K fun φ ↦ ⟨φ, rfl⟩
    let preSub : (StrongDual 𝕜 E →L[𝕜] 𝕜) →L[𝕜] (K →L[𝕜] 𝕜) :=
      ContinuousLinearMap.precomp 𝕜 K.subtypeL
    let preS'₀ : (K →L[𝕜] 𝕜) →L[𝕜] (StrongDual 𝕜 E →L[𝕜] 𝕜) :=
      ContinuousLinearMap.precomp 𝕜 S'₀
    have hfac : preS' = preS'₀.comp preSub := by
      ext Ψ φ
      rfl
    have hpre_fin : preS'.toLinearMap.HasFiniteRange := by
      rw [hfac, ContinuousLinearMap.toLinearMap_comp]
      exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
    have hS_eq : S.toLinearMap =
        J.symm.toLinearMap.comp (preS'.toLinearMap.comp J.toLinearMap) := rfl
    rw [hS_eq]
    exact (hpre_fin.comp_right _).comp_left _
  refine ⟨T.comp S, hS_fin.comp_left T.toLinearMap, fun x hx ↦ ?_⟩
  let y : F := (T.comp S) x - T x
  change q y < 1
  obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' 𝕜 (q.toLocalCompletion y)
  let ψ : StrongDual 𝕜 F :=
    g.comp ⟨q.toLocalCompletion, Seminorm.continuous_toLocalCompletion hq_cont⟩
  have hψ_le : ∀ w : F, ‖ψ w‖ ≤ q w := fun w ↦ by
    change ‖g (q.toLocalCompletion w)‖ ≤ q w
    calc
      ‖g (q.toLocalCompletion w)‖ ≤ ‖g‖ * ‖q.toLocalCompletion w‖ := g.le_opNorm _
      _ ≤ 1 * q w := by rw [q.norm_toLocalCompletion]; gcongr
      _ = q w := one_mul _
  let φ : StrongDual 𝕜 E := ψ.comp T
  have hφ_mem : φ ∈ H := by
    rw [StrongDual.mem_polar_iff]
    intro u hu
    change ‖ψ (T u)‖ ≤ 1
    exact (hψ_le (T u)).trans (by simpa [V, Seminorm.mem_closedBall_zero] using hu)
  have hφ_S : φ (S x) = (S' φ) x := by
    change φ (J.symm ((ContinuousLinearMap.precomp 𝕜 S') (J x))) = (S' φ) x
    rw [MontelSpace.apply_doubleDualCLE_symm]
    rfl
  have hq_norm : q y = ‖(S' φ - φ) x‖ := by
    have heq : (q y : 𝕜) = ψ y := by
      rw [← q.norm_toLocalCompletion y]
      exact hg_eq.symm
    calc
      q y = ‖(q y : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg q y)]
      _ = ‖ψ y‖ := by rw [heq]
      _ = ‖φ (S x - x)‖ := by simp [φ, y, map_sub]
      _ = ‖(S' φ - φ) x‖ := by rw [map_sub, hφ_S]; rfl
  rw [hq_norm]
  exact (StrongDual.apply_le_boundedSupSeminorm 𝕜 E hB (S' φ - φ) hx).trans_lt
    (hS'_approx φ hφ_mem) |>.trans (by norm_num)

end NuclearFiniteRankApprox

/-! ### 3. Topological isomorphism `(StrongDual 𝕜 E) ⊗̂_π F ≃L[𝕜] (E →L[𝕜] F)` -/

section TensorOperatorIso

namespace LocallyConvex

namespace CompletedProjectiveTensor

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul 𝕜 F]
  [PolynormableSpace 𝕜 F] [T2Space F] [CompleteSpace (E →L[𝕜] F)]

/-- **Nuclear tensor-operator isomorphism**: whenever `StrongDual 𝕜 E` is nuclear and finite-rank
operators are dense in `E →L[𝕜] F`, the canonical comparison map yields a topological linear
isomorphism `CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] (E →L[𝕜] F)` sending
`tmul φ y` to `φ.smulRight y`. -/
noncomputable def strongDualEquivCLMOfNuclearLeft
    [IsNuclearSpace 𝕜 (StrongDual 𝕜 E)]
    (hdense : closure {T : E →L[𝕜] F | T.toLinearMap.HasFiniteRange} = Set.univ) :
    CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] (E →L[𝕜] F) :=
  (IsNuclearSpace.completedProjectiveToInjectiveCLE (𝕜 := 𝕜) (E := StrongDual 𝕜 E) (F := F)).trans
    (CompletedInjectiveTensorProduct.equivCLMOfDenseFiniteRange hdense)

@[grind =]
theorem strongDualEquivCLMOfNuclearLeft_tmul
    [IsNuclearSpace 𝕜 (StrongDual 𝕜 E)]
    (hdense : closure {T : E →L[𝕜] F | T.toLinearMap.HasFiniteRange} = Set.univ)
    (φ : StrongDual 𝕜 E) (y : F) :
    strongDualEquivCLMOfNuclearLeft hdense (tmul 𝕜 (StrongDual 𝕜 E) F φ y) =
      φ.smulRight y := by
  rw [strongDualEquivCLMOfNuclearLeft, ContinuousLinearEquiv.trans_apply,
    IsNuclearSpace.completedProjectiveToInjectiveCLE_tmul,
    CompletedInjectiveTensorProduct.equivCLMOfDenseFiniteRange_tmul]

end CompletedProjectiveTensor

/-! ### 4. Concrete non-vacuity witness on `EuclideanSpace 𝕜 (Fin 2)` -/

section ApproximationWitness

/-- Concrete non-vacuity witness: `EuclideanSpace 𝕜 (Fin 2)` satisfies
`LocallyConvex.HasCompactApproximationProperty` and has the canonical tensor-operator isomorphism
`(StrongDual 𝕜 E) ⊗̂_π E ≃L[𝕜] (E →L[𝕜] E)` sending `tmul φ y` to `φ.smulRight y`. -/
theorem euclideanFinTwo_strongDualCompletedProjectiveTensorCLE_witness (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (EuclideanSpace 𝕜 (Fin 2)) ∧
      HasCompactApproximationProperty 𝕜 (EuclideanSpace 𝕜 (Fin 2)) ∧
      ∃ e : CompletedProjectiveTensor 𝕜
          (StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))) (EuclideanSpace 𝕜 (Fin 2)) ≃L[𝕜]
          (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)),
        ∀ (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))) (y : EuclideanSpace 𝕜 (Fin 2)),
          e (CompletedProjectiveTensor.tmul 𝕜 _ _ φ y) = φ.smulRight y := by
  have : IsNuclearSpace 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
    IsNuclearSpace.of_finiteDimensional
  have : IsNuclearSpace 𝕜 (StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))) :=
    IsNuclearSpace.of_finiteDimensional
  refine ⟨inferInstance, IsNuclearSpace.hasCompactApproximationProperty,
    CompletedProjectiveTensor.strongDualEquivCLMOfNuclearLeft
      IsNuclearSpace.closure_finiteRange_clm_left,
    fun φ y ↦ ?_⟩
  exact CompletedProjectiveTensor.strongDualEquivCLMOfNuclearLeft_tmul
    IsNuclearSpace.closure_finiteRange_clm_left φ y

end ApproximationWitness

end LocallyConvex

end TensorOperatorIso
