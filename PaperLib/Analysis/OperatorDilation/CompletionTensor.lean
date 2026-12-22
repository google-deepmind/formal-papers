/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Operator.Extend

import PaperLib.Analysis.OperatorDilation.MonotoneLimit

/-!
# Completed Hilbert Tensor Products of Bounded Operators and Isometries

This module develops bounded tensor-product operators `A.completionTensor B` and linear isometries
`V.completionTensor W` on completed Hilbert tensor products
`UniformSpace.Completion (E ⊗[𝕜] F) →L[𝕜] UniformSpace.Completion (G ⊗[𝕜] H)` over an
arbitrary `RCLike 𝕜`.

## Main declarations

* `ContinuousLinearMap.completionTensor`, `ContinuousLinearMap.completionTensor_def`,
  `ContinuousLinearMap.completionTensor_coe_tmul`, `ContinuousLinearMap.completionTensor_one_one`,
  `ContinuousLinearMap.completionTensor_id_id`, `ContinuousLinearMap.completionTensor_comp`,
  `ContinuousLinearMap.completionTensor_mul`, `ContinuousLinearMap.completionTensor_zero_left`,
  `ContinuousLinearMap.completionTensor_zero_right`,
  `ContinuousLinearMap.completionTensor_add_left`, `ContinuousLinearMap.completionTensor_add_right`,
  `ContinuousLinearMap.completionTensor_sub_left`, `ContinuousLinearMap.completionTensor_sub_right`,
  `ContinuousLinearMap.completionTensor_smul_left`,
  `ContinuousLinearMap.completionTensor_smul_right`,
  `ContinuousLinearMap.completionTensor_sum_left`, `ContinuousLinearMap.completionTensor_sum_right`,
  `ContinuousLinearMap.norm_completionTensor_le`, `ContinuousLinearMap.adjoint_completionTensor`,
  `ContinuousLinearMap.isSelfAdjoint_completionTensor`,
  `ContinuousLinearMap.isPositive_completionTensor`,
  `ContinuousLinearMap.isStarProjection_completionTensor`: completed Hilbert tensor products of
  bounded linear operators.
* `LinearIsometry.completionTensor`, `LinearIsometry.toContinuousLinearMap_completionTensor`,
  `LinearIsometry.completionTensor_coe_tmul`: completed Hilbert tensor products of linear
  isometries.

## References

* Palle E. T. Jorgensen, James Tian, *From Classical to Quantum: Polymorphisms in
  Non-Commutative Probability*, arXiv:2407.11846 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology UniformSpace
open scoped InnerProduct InnerProductSpace TensorProduct

namespace ContinuousLinearMap

section CompletionTensor

variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Bounded linear operator `A ⊗̂ B` on the completed Hilbert tensor product
`Completion (E ⊗[𝕜] F) →L[𝕜] Completion (G ⊗[𝕜] H)`
obtained by extending `TensorProduct.mapL A B` by continuity. -/
@[expose] noncomputable def completionTensor (A : E →L[𝕜] G) (B : F →L[𝕜] H) :
    Completion (E ⊗[𝕜] F) →L[𝕜] Completion (G ⊗[𝕜] H) :=
  (TensorProduct.mapL A B).completion

/-- Definitional characterization of `ContinuousLinearMap.completionTensor`. -/
theorem completionTensor_def (A : E →L[𝕜] G) (B : F →L[𝕜] H) :
    A.completionTensor B = (TensorProduct.mapL A B).completion := rfl

private theorem ext_completion_tmul {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
    {T₁ T₂ : Completion (E ⊗[𝕜] F) →L[𝕜] M}
    (h : ∀ (x : E) (y : F), T₁ (((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))) =
      T₂ (((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)))) : T₁ = T₂ := by
  ext Ψ; induction Ψ using Completion.induction_on with
  | hp => exact isClosed_eq T₁.continuous T₂.continuous
  | ih z => induction z with
    | tmul x y => exact h x y
    | add _ _ hz₁ hz₂ => simp only [Completion.coe_add, map_add, hz₁, hz₂]

private theorem ext_inner_completion_tmul
    {T₁ T₂ : Completion (E ⊗[𝕜] F) →L[𝕜] Completion (G ⊗[𝕜] H)}
    (h : ∀ (x₁ : E) (y₁ : F) (x₂ : G) (y₂ : H),
      ⟪(((x₂ ⊗ₜ[𝕜] y₂ : G ⊗[𝕜] H) : Completion (G ⊗[𝕜] H))),
        T₁ (((x₁ ⊗ₜ[𝕜] y₁ : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)))⟫_𝕜 =
      ⟪(((x₂ ⊗ₜ[𝕜] y₂ : G ⊗[𝕜] H) : Completion (G ⊗[𝕜] H))),
        T₂ (((x₁ ⊗ₜ[𝕜] y₁ : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)))⟫_𝕜) : T₁ = T₂ := by
  refine ext_completion_tmul fun x₁ y₁ ↦ ext_inner_left 𝕜 fun Φ ↦ ?_
  induction Φ using Completion.induction_on with
  | hp =>
    exact isClosed_eq (Completion.continuous_inner.comp (continuous_id.prodMk continuous_const))
      (Completion.continuous_inner.comp (continuous_id.prodMk continuous_const))
  | ih w => induction w with
    | tmul x₂ y₂ => exact h x₁ y₁ x₂ y₂
    | add _ _ hw₁ hw₂ => simp only [Completion.coe_add, inner_add_left, hw₁, hw₂]

/-- Action of `A.completionTensor B` on a pure tensor `x ⊗ₜ y`. -/
@[simp] theorem completionTensor_coe_tmul (A : E →L[𝕜] G) (B : F →L[𝕜] H) (x : E) (y : F) :
    A.completionTensor B (((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))) =
      (((A x ⊗ₜ[𝕜] B y : G ⊗[𝕜] H) : Completion (G ⊗[𝕜] H))) := by
  rw [completionTensor_def, ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]

/-- Completed tensor product of identity operators `1 ⊗̂ 1 = 1`. -/
@[simp] theorem completionTensor_one_one :
    (1 : E →L[𝕜] E).completionTensor (1 : F →L[𝕜] F) = 1 :=
  ext_completion_tmul fun _ _ ↦ by simp only [completionTensor_coe_tmul, one_apply_eq_self]

/-- Completed tensor product of `ContinuousLinearMap.id` operators. -/
@[simp] theorem completionTensor_id_id :
    (ContinuousLinearMap.id 𝕜 E).completionTensor (ContinuousLinearMap.id 𝕜 F) =
      ContinuousLinearMap.id 𝕜 _ :=
  ext_completion_tmul fun _ _ ↦ by simp only [completionTensor_coe_tmul, id_apply]

/-- Functoriality of `completionTensor` under operator composition. -/
theorem completionTensor_comp {E₁ E₂ E₃ F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃] [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [NormedAddCommGroup F₃] [InnerProductSpace 𝕜 F₃]
    (A₁ : E₂ →L[𝕜] E₃) (A₂ : E₁ →L[𝕜] E₂) (B₁ : F₂ →L[𝕜] F₃) (B₂ : F₁ →L[𝕜] F₂) :
    (A₁ ∘L A₂).completionTensor (B₁ ∘L B₂) = A₁.completionTensor B₁ ∘L A₂.completionTensor B₂ :=
  ext_completion_tmul fun _ _ ↦ by simp only [completionTensor_coe_tmul, comp_apply]

/-- Multiplicativity of `completionTensor` for endomorphisms. -/
theorem completionTensor_mul (A₁ A₂ : E →L[𝕜] E) (B₁ B₂ : F →L[𝕜] F) :
    (A₁ * A₂).completionTensor (B₁ * B₂) = A₁.completionTensor B₁ * A₂.completionTensor B₂ :=
  completionTensor_comp A₁ A₂ B₁ B₂

/-- Left zero simplification for `completionTensor`. -/
@[simp] theorem completionTensor_zero_left (B : F →L[𝕜] H) :
    (0 : E →L[𝕜] G).completionTensor B = 0 :=
  ext_completion_tmul fun _ _ ↦ by simp [completionTensor_coe_tmul]

/-- Right zero simplification for `completionTensor`. -/
@[simp] theorem completionTensor_zero_right (A : E →L[𝕜] G) :
    A.completionTensor (0 : F →L[𝕜] H) = 0 :=
  ext_completion_tmul fun _ _ ↦ by simp [completionTensor_coe_tmul]

/-- Left additivity for `completionTensor`. -/
theorem completionTensor_add_left (A₁ A₂ : E →L[𝕜] G) (B : F →L[𝕜] H) :
    (A₁ + A₂).completionTensor B = A₁.completionTensor B + A₂.completionTensor B :=
  ext_completion_tmul fun _ _ ↦ by
    simp [completionTensor_coe_tmul, TensorProduct.add_tmul, Completion.coe_add]

/-- Right additivity for `completionTensor`. -/
theorem completionTensor_add_right (A : E →L[𝕜] G) (B₁ B₂ : F →L[𝕜] H) :
    A.completionTensor (B₁ + B₂) = A.completionTensor B₁ + A.completionTensor B₂ :=
  ext_completion_tmul fun _ _ ↦ by
    simp [completionTensor_coe_tmul, TensorProduct.tmul_add, Completion.coe_add]

/-- Left subtraction for `completionTensor`. -/
theorem completionTensor_sub_left (A₁ A₂ : E →L[𝕜] G) (B : F →L[𝕜] H) :
    (A₁ - A₂).completionTensor B = A₁.completionTensor B - A₂.completionTensor B :=
  ext_completion_tmul fun _ _ ↦ by
    simp [completionTensor_coe_tmul, TensorProduct.sub_tmul, Completion.coe_sub]

/-- Right subtraction for `completionTensor`. -/
theorem completionTensor_sub_right (A : E →L[𝕜] G) (B₁ B₂ : F →L[𝕜] H) :
    A.completionTensor (B₁ - B₂) = A.completionTensor B₁ - A.completionTensor B₂ :=
  ext_completion_tmul fun _ _ ↦ by
    simp [completionTensor_coe_tmul, TensorProduct.tmul_sub, Completion.coe_sub]

/-- Left scalar multiplication for `completionTensor`. -/
@[simp] theorem completionTensor_smul_left (c : 𝕜) (A : E →L[𝕜] G) (B : F →L[𝕜] H) :
    (c • A).completionTensor B = c • A.completionTensor B :=
  ext_completion_tmul fun _ _ ↦ by
    simp [completionTensor_coe_tmul, ← TensorProduct.smul_tmul', Completion.coe_smul]

/-- Right scalar multiplication for `completionTensor`. -/
@[simp] theorem completionTensor_smul_right (c : 𝕜) (A : E →L[𝕜] G) (B : F →L[𝕜] H) :
    A.completionTensor (c • B) = c • A.completionTensor B :=
  ext_completion_tmul fun _ _ ↦ by
    simp [completionTensor_coe_tmul, TensorProduct.tmul_smul, Completion.coe_smul]

/-- Finite left-sum distributivity for `completionTensor`. -/
theorem completionTensor_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → (E →L[𝕜] G)) (B : F →L[𝕜] H) :
    (∑ i ∈ s, f i).completionTensor B = ∑ i ∈ s, (f i).completionTensor B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert _ _ ha ih =>
    rw [Finset.sum_insert ha, completionTensor_add_left, ih, Finset.sum_insert ha]

/-- Finite right-sum distributivity for `completionTensor`. -/
theorem completionTensor_sum_right {ι : Type*} (s : Finset ι)
    (A : E →L[𝕜] G) (g : ι → (F →L[𝕜] H)) :
    A.completionTensor (∑ i ∈ s, g i) = ∑ i ∈ s, A.completionTensor (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert _ _ ha ih =>
    rw [Finset.sum_insert ha, completionTensor_add_right, ih, Finset.sum_insert ha]

/-- Operator norm bound for `completionTensor`: `‖A.completionTensor B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem norm_completionTensor_le (A : E →L[𝕜] G) (B : F →L[𝕜] H) :
    ‖A.completionTensor B‖ ≤ ‖A‖ * ‖B‖ := by
  refine opNorm_le_bound _ (by positivity) fun Ψ ↦ ?_
  induction Ψ using Completion.induction_on with
  | hp =>
    exact isClosed_le (A.completionTensor B).continuous.norm (continuous_const.mul continuous_norm)
  | ih z =>
    rw [completionTensor_def, ContinuousLinearMap.completion_apply_coe, Completion.norm_coe,
      Completion.norm_coe]
    exact (TensorProduct.mapL A B).le_of_opNorm_le (TensorProduct.norm_mapL_le A B) z

/-- Adjoint of `A.completionTensor B` equals `A.adjoint.completionTensor B.adjoint`. -/
@[simp] theorem adjoint_completionTensor
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]
    (A : E →L[𝕜] G) (B : F →L[𝕜] H) :
    (A.completionTensor B).adjoint = A.adjoint.completionTensor B.adjoint := by
  refine ext_inner_completion_tmul fun x₁ y₁ x₂ y₂ ↦ ?_
  rw [adjoint_inner_right, completionTensor_coe_tmul, completionTensor_coe_tmul,
    Completion.inner_coe, Completion.inner_coe, TensorProduct.inner_tmul,
    TensorProduct.inner_tmul, adjoint_inner_right, adjoint_inner_right]

/-- The completed tensor product of two self-adjoint operators is self-adjoint. -/
theorem isSelfAdjoint_completionTensor [CompleteSpace E] [CompleteSpace F]
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (A.completionTensor B) := by
  rw [isSelfAdjoint_iff', adjoint_completionTensor, hA.adjoint_eq, hB.adjoint_eq]

/-- The completed tensor product of two positive operators is positive. -/
theorem isPositive_completionTensor [CompleteSpace E] [CompleteSpace F]
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} (hA : A.IsPositive) (hB : B.IsPositive) :
    (A.completionTensor B).IsPositive := by
  have hfac : (A.posSqrt.completionTensor B.posSqrt).adjoint ∘L
      (A.posSqrt.completionTensor B.posSqrt) = A.completionTensor B := by
    rw [adjoint_completionTensor, ContinuousLinearMap.adjoint_posSqrt,
      ContinuousLinearMap.adjoint_posSqrt, ← completionTensor_comp,
      ContinuousLinearMap.posSqrt_comp_posSqrt (nonneg_iff_isPositive.mpr hA),
      ContinuousLinearMap.posSqrt_comp_posSqrt (nonneg_iff_isPositive.mpr hB)]
  rw [← hfac]; exact isPositive_adjoint_comp_self _

/-- The completed tensor product of two orthogonal (`star`) projections is an orthogonal
projection. -/
theorem isStarProjection_completionTensor [CompleteSpace E] [CompleteSpace F]
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} (hA : IsStarProjection A) (hB : IsStarProjection B) :
    IsStarProjection (A.completionTensor B) := by
  refine (isStarProjection_iff' (p := A.completionTensor B)).2 ⟨?_, ?_⟩
  · rw [← completionTensor_mul, hA.isIdempotentElem.eq, hB.isIdempotentElem.eq]
  · exact (isSelfAdjoint_completionTensor hA.isSelfAdjoint hB.isSelfAdjoint).star_eq

end CompletionTensor

end ContinuousLinearMap

namespace LinearIsometry

section CompletionTensor

variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Linear isometry `V ⊗̂ W` on the completed Hilbert tensor product
`Completion (E ⊗[𝕜] F) →ₗᵢ[𝕜] Completion (G ⊗[𝕜] H)`
induced by two linear isometries `V` and `W`. -/
@[expose] noncomputable def completionTensor (V : E →ₗᵢ[𝕜] G) (W : F →ₗᵢ[𝕜] H) :
    Completion (E ⊗[𝕜] F) →ₗᵢ[𝕜] Completion (G ⊗[𝕜] H) :=
  (TensorProduct.mapIsometry V W).completion

/-- Coercion of `LinearIsometry.completionTensor` to a continuous linear map equals
`ContinuousLinearMap.completionTensor`. -/
@[simp] theorem toContinuousLinearMap_completionTensor (V : E →ₗᵢ[𝕜] G) (W : F →ₗᵢ[𝕜] H) :
    (V.completionTensor W).toContinuousLinearMap =
      V.toContinuousLinearMap.completionTensor W.toContinuousLinearMap := by
  rw [completionTensor, LinearIsometry.toContinuousLinearMap_completion,
    TensorProduct.toContinuousLinearMap_mapIsometry, ContinuousLinearMap.completionTensor_def]

/-- Action of `V.completionTensor W` on a pure tensor `x ⊗ₜ y`. -/
@[simp] theorem completionTensor_coe_tmul (V : E →ₗᵢ[𝕜] G) (W : F →ₗᵢ[𝕜] H) (x : E) (y : F) :
    V.completionTensor W (((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))) =
      (((V x ⊗ₜ[𝕜] W y : G ⊗[𝕜] H) : Completion (G ⊗[𝕜] H))) := by
  rw [← LinearIsometry.coe_toContinuousLinearMap, toContinuousLinearMap_completionTensor,
    ContinuousLinearMap.completionTensor_coe_tmul]; rfl

end CompletionTensor

end LinearIsometry
