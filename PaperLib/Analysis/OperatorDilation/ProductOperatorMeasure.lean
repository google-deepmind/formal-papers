/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.CompletionTensor
public import PaperLib.Analysis.OperatorDilation.OperatorMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Prod

import PaperLib.Analysis.OperatorDilation.MonotoneLimit
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.MeasureTheory.MeasurableSpace.Prod
import TauCeti.MeasureTheory.Measure.ProdApproximation

/-!
# Product Positive Operator-Valued Measures

This module constructs the unique product positive operator-valued measure `Q₁.prod Q₂` on
`(X₁ × X₂, MeasurableSpace.prod)` acting on the completed Hilbert tensor product
`UniformSpace.Completion (H₁ ⊗[ℂ] H₂)`, together with its rectangle evaluation, Fubini integral
formula, uniqueness, coordinate marginals, and isometric compression.

## Main declarations

* `OperatorDilation.PosOpValMeasure.prod`: product POVM `Q₁ ⊗ Q₂` on
  `UniformSpace.Completion (H₁ ⊗[ℂ] H₂)`.
* `OperatorDilation.PosOpValMeasure.prod_op_prod`: evaluation on measurable rectangles
  `(Q₁.prod Q₂).op (A ×ˢ B) _ = (Q₁.op A hA).completionTensor (Q₂.op B hB)`.
* `OperatorDilation.PosOpValMeasure.polarizedComplexMeasure_prod_coe_tmul`: product complex
  measure identity on pure tensors.
* `OperatorDilation.PosOpValMeasure.inner_prod_op_coe_tmul_eq_integral`: iterated Fubini integral
  formula for pure-tensor matrix elements of `Q₁.prod Q₂`.
* `OperatorDilation.PosOpValMeasure.prod_unique`: uniqueness of `Q₁.prod Q₂` from its values on
  measurable rectangles.
* `OperatorDilation.PosOpValMeasure.prod_map_fst`,
  `OperatorDilation.PosOpValMeasure.prod_map_snd`: first and second coordinate pushforward marginals
  of `Q₁.prod Q₂`.
* `OperatorDilation.PosOpValMeasure.compress`: isometric compression `V† ∘L Q(·) ∘L V` of a POVM.

## References

* Palle E. T. Jorgensen, James Tian, *From Classical to Quantum: Polymorphisms in
  Non-Commutative Probability*, arXiv:2407.11846 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Function Topology UniformSpace
open scoped InnerProduct InnerProductSpace ENNReal NNReal ComplexOrder ComplexConjugate
open scoped TensorProduct symmDiff

namespace OperatorDilation

namespace PosOpValMeasure

section Compression

variable {X H K : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Isometric compression `V† ∘L Q(·) ∘L V` of a POVM `Q` along a linear isometry
`V : H →ₗᵢ[ℂ] K`. -/
@[expose] noncomputable def compress (Q : PosOpValMeasure X K) (V : H →ₗᵢ[ℂ] K) :
    PosOpValMeasure X H where
  op B hB := V.toContinuousLinearMap.adjoint ∘L Q.op B hB ∘L V.toContinuousLinearMap
  diag ξ := Q.diag (V ξ)
  diag_finite ξ := Q.diag_finite (V ξ)
  inner_op B hB ξ := by simp [ContinuousLinearMap.adjoint_inner_right, Q.inner_op]
  op_univ := ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ by
    simp only [Q.op_univ, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
      V.inner_map_map, ContinuousLinearMap.id_apply]

/-- Evaluation of `Q.compress V` on a measurable set `B`. -/
@[simp]
theorem compress_op (Q : PosOpValMeasure X K) (V : H →ₗᵢ[ℂ] K)
    (B : Set X) (hB : MeasurableSet B) :
    (Q.compress V).op B hB =
      V.toContinuousLinearMap.adjoint ∘L Q.op B hB ∘L V.toContinuousLinearMap :=
  rfl

/-- Diagonal measures of `Q.compress V` pull back via `V`. -/
@[simp]
theorem compress_diag (Q : PosOpValMeasure X K) (V : H →ₗᵢ[ℂ] K) (ξ : H) :
    (Q.compress V).diag ξ = Q.diag (V ξ) :=
  rfl

end Compression

end PosOpValMeasure

section ProductConstruction

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma ext_inner_completion_tmul
    {T₁ T₂ : Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] Completion (H₁ ⊗[ℂ] H₂)}
    (h : ∀ (x₁ : H₁) (y₁ : H₂) (x₂ : H₁) (y₂ : H₂),
      ⟪(((x₂ ⊗ₜ[ℂ] y₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))),
        T₁ (((x₁ ⊗ₜ[ℂ] y₁ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))⟫_ℂ =
      ⟪(((x₂ ⊗ₜ[ℂ] y₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))),
        T₂ (((x₁ ⊗ₜ[ℂ] y₁ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))⟫_ℂ) : T₁ = T₂ := by
  have h1 : ∀ (x₁ : H₁) (y₁ : H₂),
      T₁ (((x₁ ⊗ₜ[ℂ] y₁ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))) =
      T₂ (((x₁ ⊗ₜ[ℂ] y₁ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))) := fun x₁ y₁ ↦ by
    refine ext_inner_left ℂ fun Φ ↦ ?_
    induction Φ using Completion.induction_on with
    | hp =>
      exact isClosed_eq (Completion.continuous_inner.comp (continuous_id.prodMk continuous_const))
        (Completion.continuous_inner.comp (continuous_id.prodMk continuous_const))
    | ih w => induction w with
      | tmul x₂ y₂ => exact h x₁ y₁ x₂ y₂
      | add _ _ hw₁ hw₂ => simp only [Completion.coe_add, inner_add_left, hw₁, hw₂]
  ext Ψ
  induction Ψ using Completion.induction_on with
  | hp => exact isClosed_eq T₁.continuous T₂.continuous
  | ih z => induction z with
    | tmul x y => exact h1 x y
    | add _ _ hz₁ hz₂ => simp only [Completion.coe_add, map_add, hz₁, hz₂]

private lemma vectorMeasure_prod_add_left (μ₁ μ₂ : ComplexMeasure X₁) (ν : ComplexMeasure X₂)
    [IsFiniteMeasure μ₁.variation] [IsFiniteMeasure μ₂.variation] [IsFiniteMeasure ν.variation] :
    (μ₁ + μ₂).prod ν (ContinuousLinearMap.mul ℝ ℂ) =
      μ₁.prod ν (ContinuousLinearMap.mul ℝ ℂ) + μ₂.prod ν (ContinuousLinearMap.mul ℝ ℂ) := by
  have : IsFiniteMeasure (μ₁ + μ₂).variation :=
    ⟨lt_of_le_of_lt (VectorMeasure.variation_add_le Set.univ) (by simp [measure_lt_top])⟩
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t hs ht ↦ ?_
  simp only [add_apply, VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply']; ring

private lemma vectorMeasure_prod_add_right (μ : ComplexMeasure X₁) (ν₁ ν₂ : ComplexMeasure X₂)
    [IsFiniteMeasure ν₁.variation] [IsFiniteMeasure ν₂.variation] :
    μ.prod (ν₁ + ν₂) (ContinuousLinearMap.mul ℝ ℂ) =
      μ.prod ν₁ (ContinuousLinearMap.mul ℝ ℂ) + μ.prod ν₂ (ContinuousLinearMap.mul ℝ ℂ) := by
  have : IsFiniteMeasure (ν₁ + ν₂).variation :=
    ⟨lt_of_le_of_lt (VectorMeasure.variation_add_le Set.univ) (by simp [measure_lt_top])⟩
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t hs ht ↦ ?_
  simp only [add_apply, VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply']; ring

private lemma vectorMeasure_prod_smul_left (c : ℂ) (μ : ComplexMeasure X₁) (ν : ComplexMeasure X₂)
    [IsFiniteMeasure ν.variation] :
    (c • μ).prod ν (ContinuousLinearMap.mul ℝ ℂ) =
      c • μ.prod ν (ContinuousLinearMap.mul ℝ ℂ) := by
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t hs ht ↦ ?_
  simp only [smul_apply, VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
  ring

private lemma vectorMeasure_prod_smul_right (c : ℂ) (μ : ComplexMeasure X₁)
    (ν : ComplexMeasure X₂) [IsFiniteMeasure ν.variation] :
    μ.prod (c • ν) (ContinuousLinearMap.mul ℝ ℂ) =
      c • μ.prod ν (ContinuousLinearMap.mul ℝ ℂ) := by
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t hs ht ↦ ?_
  simp only [smul_apply, VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
  ring

private noncomputable def prodRightBilin
    (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂) (ψ₁ : H₁) (ψ₂ : H₂) :
    H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] ComplexMeasure (X₁ × X₂) where
  toFun ξ₁ :=
    { toFun := fun ξ₂ ↦ (Q₁.polarizedComplexMeasure ψ₁ ξ₁).prod
        (Q₂.polarizedComplexMeasure ψ₂ ξ₂) (ContinuousLinearMap.mul ℝ ℂ)
      map_add' := fun _ _ ↦ by
        rw [Q₂.polarizedComplexMeasure_add_right, vectorMeasure_prod_add_right]
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, Q₂.polarizedComplexMeasure_smul_right,
          vectorMeasure_prod_smul_right] }
  map_add' _ _ := by
    ext ξ₂ S hS
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_apply,
      Q₁.polarizedComplexMeasure_add_right, vectorMeasure_prod_add_left]
  map_smul' _ _ := by
    ext ξ₂ S hS
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      smul_apply, smul_eq_mul, Q₁.polarizedComplexMeasure_smul_right, vectorMeasure_prod_smul_left]

private noncomputable def prodComplexMeasure
    (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂) :
    H₁ ⊗[ℂ] H₂ →ₛₗ[starRingEnd ℂ] H₁ ⊗[ℂ] H₂ →ₗ[ℂ] ComplexMeasure (X₁ × X₂) :=
  TensorProduct.lift
    { toFun := fun ψ₁ ↦
        { toFun := fun ψ₂ ↦ TensorProduct.lift (prodRightBilin Q₁ Q₂ ψ₁ ψ₂)
          map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
            simp only [TensorProduct.lift.tmul, prodRightBilin, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.add_apply, Q₂.polarizedComplexMeasure_add_left,
              vectorMeasure_prod_add_right]
          map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
            simp only [TensorProduct.lift.tmul, prodRightBilin, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.smul_apply, Q₂.polarizedComplexMeasure_smul_left,
              vectorMeasure_prod_smul_right, starRingEnd_apply] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, TensorProduct.lift.tmul,
          prodRightBilin, Q₁.polarizedComplexMeasure_add_left, vectorMeasure_prod_add_left]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, TensorProduct.lift.tmul,
          prodRightBilin, Q₁.polarizedComplexMeasure_smul_left, vectorMeasure_prod_smul_left,
          starRingEnd_apply] }

private lemma prodComplexMeasure_tmul
    (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂) (ψ₁ ξ₁ : H₁) (ψ₂ ξ₂ : H₂) :
    prodComplexMeasure Q₁ Q₂ (ψ₁ ⊗ₜ[ℂ] ψ₂) (ξ₁ ⊗ₜ[ℂ] ξ₂) =
      (Q₁.polarizedComplexMeasure ψ₁ ξ₁).prod (Q₂.polarizedComplexMeasure ψ₂ ξ₂)
        (ContinuousLinearMap.mul ℝ ℂ) := rfl

private lemma isFiniteMeasure_variation_prodComplexMeasure
    (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂) (u v : H₁ ⊗[ℂ] H₂) :
    IsFiniteMeasure (prodComplexMeasure Q₁ Q₂ u v).variation := by
  induction u with
  | tmul _ _ =>
    induction v with
    | tmul _ _ => rw [prodComplexMeasure_tmul]; infer_instance
    | add _ _ _ _ =>
      rw [map_add]
      exact ⟨lt_of_le_of_lt (VectorMeasure.variation_add_le Set.univ) (by simp [measure_lt_top])⟩
  | add _ _ _ _ =>
    rw [map_add, LinearMap.add_apply]
    exact ⟨lt_of_le_of_lt (VectorMeasure.variation_add_le Set.univ) (by simp [measure_lt_top])⟩

private lemma prodComplexMeasure_prod_eq_inner
    (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂) (u v : H₁ ⊗[ℂ] H₂)
    (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B) :
    (prodComplexMeasure Q₁ Q₂ u v) (A ×ˢ B) =
      ⟪(((u : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))),
        ((Q₁.op A hA).completionTensor (Q₂.op B hB))
          (((v : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))⟫_ℂ := by
  induction u with
  | tmul _ _ =>
    induction v with
    | tmul _ _ =>
      rw [prodComplexMeasure_tmul, VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply',
        Q₁.polarizedComplexMeasure_apply _ _ A hA, Q₂.polarizedComplexMeasure_apply _ _ B hB,
        ContinuousLinearMap.completionTensor_coe_tmul, Completion.inner_coe,
        TensorProduct.inner_tmul]
    | add _ _ hv₁ hv₂ =>
      simp only [map_add, add_apply, Completion.coe_add, inner_add_right, hv₁, hv₂]
  | add _ _ hu₁ hu₂ =>
    simp only [map_add, LinearMap.add_apply, add_apply, Completion.coe_add,
      inner_add_left, hu₁, hu₂]

private lemma exists_booleanAtoms_partition {X : Type*} [MeasurableSpace X]
    {n : ℕ} (A : Fin n → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    ∃ atom : (Fin n → Bool) → Set X,
      (∀ ε, MeasurableSet (atom ε)) ∧ Pairwise (Disjoint on atom) ∧
      (⋃ ε : Fin n → Bool, atom ε) = Set.univ ∧
      (∀ i : Fin n,
        A i = ⋃ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦ ε i = true), atom ε) ∧
      (∀ ε i, ε i = true → atom ε ⊆ A i) := by
  classical
  let atom : (Fin n → Bool) → Set X := fun ε ↦ ⋂ i : Fin n, if ε i then A i else (A i)ᶜ
  refine ⟨atom, fun ε ↦ MeasurableSet.iInter fun i ↦ by cases ε i <;> simp [hA i, (hA i).compl],
    fun ε₁ ε₂ hne ↦ ?_, ?_, fun i ↦ ?_, fun ε i hi ↦ (Set.iInter_subset _ i).trans (by simp [hi])⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine Disjoint.mono (Set.iInter_subset _ i) (Set.iInter_subset _ i) ?_
    cases c1 : ε₁ i <;> cases c2 : ε₂ i <;>
      simp_all [disjoint_compl_left, disjoint_compl_right]
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨fun i ↦ decide (x ∈ A i),
      Set.mem_iInter.mpr fun i ↦ by by_cases h : x ∈ A i <;> simp [h]⟩
  · ext x; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, atom,
      Set.mem_iInter]
    exact ⟨fun hxi ↦ ⟨fun k ↦ decide (x ∈ A k), by simp [hxi],
      fun k ↦ by by_cases h : x ∈ A k <;> simp [h]⟩, fun ⟨ε, hi, hx⟩ ↦ by simpa [hi] using hx i⟩

private lemma povm_sum_partition {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : PosOpValMeasure X H) {ι : Type*} [Fintype ι] (E : ι → Set X)
    (hE : ∀ i, MeasurableSet (E i)) (hdisj : Pairwise (Disjoint on E))
    (huniv : (⋃ i, E i) = Set.univ) : (∑ i : ι, Q.op (E i) (hE i)) = 1 := by
  have hsum := Q.op_finset_biUnion Finset.univ (fun _ _ _ _ hne ↦ hdisj hne) fun i _ ↦ hE i
  rw [Finset.sum_attach Finset.univ fun i ↦ Q.op (E i) (hE i)] at hsum
  rw [← hsum, Q.op_congr (by simpa using huniv) _ MeasurableSet.univ, Q.op_univ,
    ContinuousLinearMap.one_def]

private lemma povm_op_eq_sum_booleanAtoms {Y K : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : PosOpValMeasure Y K) {n : ℕ} (S : Fin n → Set Y) (hS : ∀ i, MeasurableSet (S i))
    (G : (Fin n → Bool) → Set Y) (hG_meas : ∀ ε, MeasurableSet (G ε))
    (hG_disj : Pairwise (Disjoint on G))
    (hG_eq : ∀ i : Fin n,
      S i = ⋃ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦ ε i = true), G ε)
    (i : Fin n) : Q.op (S i) (hS i) =
      ∑ ε : Fin n → Bool, if ε i = true then Q.op (G ε) (hG_meas ε) else 0 := by
  rw [Q.op_congr (hG_eq i) (hS i) (Finset.measurableSet_biUnion _ fun ε _ ↦ hG_meas ε),
    Q.op_finset_biUnion _ (fun _ _ _ _ hne ↦ hG_disj hne) (fun ε _ ↦ hG_meas ε),
    Finset.sum_attach (Finset.univ.filter fun ε : Fin n → Bool ↦ ε i = true)
      fun ε ↦ Q.op (G ε) (hG_meas ε), Finset.sum_filter]

private lemma finsetRectOp_isPositive_and_le_one
    (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    {n : ℕ} (A : Fin n → Set X₁) (hA : ∀ i, MeasurableSet (A i))
    (B : Fin n → Set X₂) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Disjoint on fun i ↦ A i ×ˢ B i)) :
    let T := ∑ i : Fin n, (Q₁.op (A i) (hA i)).completionTensor (Q₂.op (B i) (hB i))
    T.IsPositive ∧ T ≤ 1 := by
  classical
  intro T
  refine ⟨ContinuousLinearMap.isPositive_sum Finset.univ fun i _ ↦
    ContinuousLinearMap.isPositive_completionTensor (Q₁.isPositive_op _ _) (Q₂.isPositive_op _ _),
    ?_⟩
  obtain ⟨E, hE_meas, hE_disj, hE_univ, hE_eq, hE_sub⟩ := exists_booleanAtoms_partition A hA
  obtain ⟨F, hF_meas, hF_disj, hF_univ, hF_eq, hF_sub⟩ := exists_booleanAtoms_partition B hB
  let P : (Fin n → Bool) → (Fin n → Bool) → (Completion (H₁ ⊗[ℂ] H₂) →L[ℂ]
      Completion (H₁ ⊗[ℂ] H₂)) := fun ε δ ↦
    (Q₁.op (E ε) (hE_meas ε)).completionTensor (Q₂.op (F δ) (hF_meas δ))
  have hT_expand : T = ∑ ε : Fin n → Bool, ∑ δ : Fin n → Bool,
      ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ε i = true ∧ δ i = true), P ε δ := by
    have hterm : ∀ i : Fin n, (Q₁.op (A i) (hA i)).completionTensor (Q₂.op (B i) (hB i)) =
        ∑ ε : Fin n → Bool, ∑ δ : Fin n → Bool, if ε i = true ∧ δ i = true then P ε δ else 0 :=
      fun i ↦ by
        rw [povm_op_eq_sum_booleanAtoms Q₁ A hA E hE_meas hE_disj hE_eq i,
          povm_op_eq_sum_booleanAtoms Q₂ B hB F hF_meas hF_disj hF_eq i,
          ContinuousLinearMap.completionTensor_sum_left]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [ContinuousLinearMap.completionTensor_sum_right]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        by_cases hε : ε i = true <;> by_cases hδ : δ i = true <;> simp [hε, hδ, P]
    simp_rw [T, hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun δ _ ↦
      (Finset.sum_filter (fun i : Fin n ↦ ε i = true ∧ δ i = true) (fun _ ↦ P ε δ)).symm
  have hcell_le : ∀ ε δ : Fin n → Bool,
      (∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ε i = true ∧ δ i = true), P ε δ) ≤ P ε δ := by
    intro ε δ; set s := Finset.univ.filter (fun i : Fin n ↦ ε i = true ∧ δ i = true)
    by_cases hE_empty : E ε = ∅
    · simp [P, Q₁.op_congr hE_empty (hE_meas ε) MeasurableSet.empty]
    · by_cases hF_empty : F δ = ∅
      · simp [P, Q₂.op_congr hF_empty (hF_meas δ) MeasurableSet.empty]
      · obtain ⟨x₁, hx₁⟩ := Set.ne_empty_iff_nonempty.mp hE_empty
        obtain ⟨x₂, hx₂⟩ := Set.ne_empty_iff_nonempty.mp hF_empty
        have hcard : s.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
          by_contra hne; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          exact Set.disjoint_left.mp (hdisj hne)
            (Set.mk_mem_prod (hE_sub ε i₁ hi₁.1 hx₁) (hF_sub δ i₁ hi₁.2 hx₂))
            (Set.mk_mem_prod (hE_sub ε i₂ hi₂.1 hx₁) (hF_sub δ i₂ hi₂.2 hx₂))
        rcases Finset.eq_empty_or_nonempty s with hs_empty | ⟨i₀, hi₀⟩
        · rw [hs_empty, Finset.sum_empty]
          exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
            (ContinuousLinearMap.isPositive_completionTensor
              (Q₁.isPositive_op _ _) (Q₂.isPositive_op _ _))
        · rw [Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hi₀, fun i hi ↦ Finset.card_le_one.mp hcard i hi i₀ hi₀⟩, Finset.sum_singleton]
  exact (hT_expand ▸ Finset.sum_le_sum fun ε _ ↦
    Finset.sum_le_sum fun δ _ ↦ hcell_le ε δ).trans_eq (by
    simp_rw [P, ← ContinuousLinearMap.completionTensor_sum_right,
      ← ContinuousLinearMap.completionTensor_sum_left,
      povm_sum_partition Q₁ E hE_meas hE_disj hE_univ,
      povm_sum_partition Q₂ F hF_meas hF_disj hF_univ,
      ContinuousLinearMap.completionTensor_one_one])

private lemma enorm_sub_le_variation_symmDiff {α : Type*} [MeasurableSpace α]
    (μ : ComplexMeasure α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ‖μ s - μ t‖ₑ ≤ μ.variation (s ∆ t) := by
  have hdisj_ts : Disjoint (s ∩ t) (t \ s) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_left
  conv_lhs => arg 1; arg 1; rw [(Set.inter_union_sdiff s t).symm,
    VectorMeasure.of_union disjoint_inf_sdiff (hs.inter ht) (hs.diff ht)]
  conv_lhs => arg 1; arg 2; rw [(Set.inter_union_sdiff t s).symm.trans (by rw [Set.inter_comm]),
    VectorMeasure.of_union hdisj_ts (hs.inter ht) (ht.diff hs)]
  rw [add_sub_add_left_eq_sub]
  exact eNorm_sub_le.trans ((add_le_add (VectorMeasure.eNorm_measure_le_variation _ _)
    (VectorMeasure.eNorm_measure_le_variation _ _)).trans_eq
    (measure_union disjoint_sdiff_sdiff (ht.diff hs)).symm)

private lemma measurableSet_sUnion_finsetRect (I : Finset (Set (X₁ × X₂)))
    (hI : ∀ r ∈ I, ∃ a : Set X₁, MeasurableSet a ∧ ∃ b : Set X₂, MeasurableSet b ∧ r = a ×ˢ b) :
    MeasurableSet (⋃₀ (I : Set (Set (X₁ × X₂)))) := by
  rw [Set.sUnion_eq_biUnion]
  exact Finset.measurableSet_biUnion I fun r hr ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := hI r hr; exact ha.prod hb

private lemma exists_finsetRectOp_approx (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    {S : Set (X₁ × X₂)} (hS : MeasurableSet S) (u v : H₁ ⊗[ℂ] H₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] Completion (H₁ ⊗[ℂ] H₂), T.IsPositive ∧ T ≤ 1 ∧
      ‖(prodComplexMeasure Q₁ Q₂ u u) S - ⟪(((u : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))),
        T (((u : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))⟫_ℂ‖ < ε ∧
      ‖(prodComplexMeasure Q₁ Q₂ u v) S - ⟪(((u : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))),
        T (((v : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))⟫_ℂ‖ < ε ∧
      ‖(prodComplexMeasure Q₁ Q₂ v u) S - ⟪(((v : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))),
        T (((u : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))⟫_ℂ‖ < ε := by
  classical
  have := isFiniteMeasure_variation_prodComplexMeasure Q₁ Q₂ u u
  have := isFiniteMeasure_variation_prodComplexMeasure Q₁ Q₂ u v
  have := isFiniteMeasure_variation_prodComplexMeasure Q₁ Q₂ v u
  let ρ : Measure (X₁ × X₂) := (prodComplexMeasure Q₁ Q₂ u u).variation +
      ((prodComplexMeasure Q₁ Q₂ u v).variation + (prodComplexMeasure Q₁ Q₂ v u).variation)
  obtain ⟨I, hIrect, hIdisj, _, hIapprox⟩ :=
    TauCeti.MeasureTheory.exists_finset_prod_measure_symmDiff_lt ρ hS (ENNReal.ofReal_pos.mpr hε)
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let A : Fin I.card → Set X₁ := fun i ↦ (hIrect (e i).val (e i).property).choose
  let B : Fin I.card → Set X₂ :=
    fun i ↦ (hIrect (e i).val (e i).property).choose_spec.2.choose
  have hA : ∀ i, MeasurableSet (A i) :=
    fun i ↦ (hIrect (e i).val (e i).property).choose_spec.1
  have hB : ∀ i, MeasurableSet (B i) :=
    fun i ↦ (hIrect (e i).val (e i).property).choose_spec.2.choose_spec.1
  have hAB : ∀ i : Fin I.card, (e i).val = A i ×ˢ B i :=
    fun i ↦ (hIrect (e i).val (e i).property).choose_spec.2.choose_spec.2
  obtain ⟨hT_pos, hT_le⟩ := finsetRectOp_isPositive_and_le_one Q₁ Q₂ A hA B hB fun i j hij ↦ by
    change Disjoint (A i ×ˢ B i) (A j ×ˢ B j); rw [← hAB i, ← hAB j]
    exact hIdisj (e i).property (e j).property (fun h ↦ hij (e.injective (Subtype.ext h)))
  let T := ∑ i : Fin I.card, (Q₁.op (A i) (hA i)).completionTensor (Q₂.op (B i) (hB i))
  have hbound : ∀ (x y : H₁ ⊗[ℂ] H₂), (prodComplexMeasure Q₁ Q₂ x y).variation ≤ ρ →
      ‖(prodComplexMeasure Q₁ Q₂ x y) S - ⟪(((x : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))),
          T (((y : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))⟫_ℂ‖ < ε := fun x y hle ↦ by
    rw [show ⟪(((x : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))),
        T (((y : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))⟫_ℂ =
        (prodComplexMeasure Q₁ Q₂ x y) (⋃₀ (I : Set (Set (X₁ × X₂)))) by
      rw [Set.sUnion_eq_biUnion]; simp_rw [Finset.mem_coe]
      rw [VectorMeasure.of_biUnion_finset (f := fun r : Set (X₁ × X₂) ↦ r) hIdisj (fun r hr ↦ by
          obtain ⟨a, ha, b, hb, rfl⟩ := hIrect r hr; exact ha.prod hb),
        (Finset.sum_coe_sort I fun r ↦ (prodComplexMeasure Q₁ Q₂ x y) r).symm,
        Fintype.sum_equiv e.symm (fun r : I ↦ (prodComplexMeasure Q₁ Q₂ x y) r)
          (fun i : Fin I.card ↦ (prodComplexMeasure Q₁ Q₂ x y) (A i ×ˢ B i))
          (fun r ↦ by rw [← hAB (e.symm r), e.apply_symm_apply])]
      simp only [T, _root_.sum_apply, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        (prodComplexMeasure_prod_eq_inner Q₁ Q₂ x y (A i) (hA i) (B i) (hB i)).symm,
      ← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm]
    have hvar := enorm_sub_le_variation_symmDiff
      (prodComplexMeasure Q₁ Q₂ x y) hS (measurableSet_sUnion_finsetRect I hIrect)
    rw [symmDiff_comm] at hvar
    exact hvar.trans_lt ((hle _).trans_lt hIapprox)
  refine ⟨T, hT_pos, hT_le, hbound u u (Measure.le_intro fun _ _ _ ↦ le_self_add),
    hbound u v (Measure.le_intro fun _ _ _ ↦ le_add_of_le_right le_self_add),
    hbound v u (Measure.le_intro fun _ _ _ ↦ le_add_of_le_right le_add_self)⟩

private lemma prodComplexMeasure_hermitian
    (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    {S : Set (X₁ × X₂)} (hS : MeasurableSet S) (u v : H₁ ⊗[ℂ] H₂) :
    star ((prodComplexMeasure Q₁ Q₂ v u) S) = (prodComplexMeasure Q₁ Q₂ u v) S := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨T, hT_pos, _, _, huv, hvu⟩ := exists_finsetRectOp_approx Q₁ Q₂ hS u v (half_pos hε)
  have hsym : star ⟪(v : Completion (H₁ ⊗[ℂ] H₂)), T (u : Completion (H₁ ⊗[ℂ] H₂))⟫_ℂ =
      ⟪(u : Completion (H₁ ⊗[ℂ] H₂)), T (v : Completion (H₁ ⊗[ℂ] H₂))⟫_ℂ := by
    rw [← starRingEnd_apply, inner_conj_symm, hT_pos.inner_left_eq_inner_right]
  rw [dist_eq_norm, show star ((prodComplexMeasure Q₁ Q₂ v u) S) -
    (prodComplexMeasure Q₁ Q₂ u v) S =
    star ((prodComplexMeasure Q₁ Q₂ v u) S - ⟪(v : Completion (H₁ ⊗[ℂ] H₂)),
      T (u : Completion (H₁ ⊗[ℂ] H₂))⟫_ℂ) + (⟪(u : Completion (H₁ ⊗[ℂ] H₂)),
      T (v : Completion (H₁ ⊗[ℂ] H₂))⟫_ℂ - (prodComplexMeasure Q₁ Q₂ u v) S) by
    rw [star_sub, hsym]; ring]
  exact (norm_add_le _ _).trans (by
    rw [norm_star, norm_sub_rev ⟪(u : Completion (H₁ ⊗[ℂ] H₂)), _⟫_ℂ]
    exact (add_le_add hvu.le huv.le).trans_eq (add_halves ε))

private lemma prodComplexMeasure_diag_bounds
    (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    {S : Set (X₁ × X₂)} (hS : MeasurableSet S) (u : H₁ ⊗[ℂ] H₂) :
    0 ≤ ((prodComplexMeasure Q₁ Q₂ u u) S).re ∧ ((prodComplexMeasure Q₁ Q₂ u u) S).im = 0 ∧
      ((prodComplexMeasure Q₁ Q₂ u u) S).re ≤ ‖u‖ ^ 2 := by
  have habs_re : ∀ (z w : ℂ) {ε : ℝ}, ‖z - w‖ < ε → |z.re - w.re| ≤ ε :=
    fun z w _ h ↦ (Complex.sub_re z w ▸ Complex.abs_re_le_norm (z - w)).trans h.le
  refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, Complex.conj_eq_iff_im.mp (by
      simpa only [starRingEnd_apply] using prodComplexMeasure_hermitian Q₁ Q₂ hS u u),
    le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · obtain ⟨T, hT_pos, _, huu, _, _⟩ := exists_finsetRectOp_approx Q₁ Q₂ hS u u hε
    have hre := hT_pos.re_inner_nonneg_right (u : Completion (H₁ ⊗[ℂ] H₂))
    rw [RCLike.re_eq_complex_re] at hre
    have hdiff := habs_re _ _ huu
    rw [abs_sub_comm] at hdiff
    linarith [(le_abs_self _).trans hdiff]
  · obtain ⟨T, hT_pos, hT_le, huu, _, _⟩ := exists_finsetRectOp_approx Q₁ Q₂ hS u u hε
    have h0 := hT_le.re_inner_nonneg_left (u : Completion (H₁ ⊗[ℂ] H₂))
    rw [_root_.sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      Completion.norm_coe, RCLike.re_eq_complex_re, hT_pos.inner_left_eq_inner_right] at h0
    linarith [(le_abs_self _).trans (habs_re _ _ huu)]

private lemma norm_prodComplexMeasure_le (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    {S : Set (X₁ × X₂)} (hS : MeasurableSet S) (u v : H₁ ⊗[ℂ] H₂) :
    ‖(prodComplexMeasure Q₁ Q₂ u v) S‖ ≤ 1 * ‖u‖ * ‖v‖ := by
  let q : H₁ ⊗[ℂ] H₂ → H₁ ⊗[ℂ] H₂ → ℂ := fun x y ↦ (prodComplexMeasure Q₁ Q₂ x y) S
  have hmul_conj : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
    fun z ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  have hquad : ∀ (x y : H₁ ⊗[ℂ] H₂) (t : ℂ),
      0 ≤ (q x x).re + 2 * (t * q x y).re + ‖t‖ ^ 2 * (q y y).re := fun x y t ↦ by
    have h0 := (prodComplexMeasure_diag_bounds Q₁ Q₂ hS (x + t • y)).1
    have hexp : q (x + t • y) (x + t • y) =
        q x x + t * q x y + star t * q y x + (star t * t) * q y y := by
      simp only [q, map_add, map_smulₛₗ, starRingEnd_apply, RingHom.id_apply,
        LinearMap.add_apply, LinearMap.smul_apply, add_apply, smul_apply, smul_eq_mul]; ring
    have hre_sym : (star t * q y x).re = (t * q x y).re := by
      dsimp only [q]; rw [← prodComplexMeasure_hermitian Q₁ Q₂ hS y x, mul_comm, ← star_mul,
        ← starRingEnd_apply, Complex.conj_re]
    change 0 ≤ (q (x + t • y) (x + t • y)).re at h0
    rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, hre_sym, hmul_conj t,
      Complex.re_ofReal_mul] at h0; linarith
  obtain ⟨hu_nonneg, _, hu_le⟩ := prodComplexMeasure_diag_bounds Q₁ Q₂ hS u
  obtain ⟨hv_nonneg, _, hv_le⟩ := prodComplexMeasure_diag_bounds Q₁ Q₂ hS v
  have htq : ∀ r : ℝ, ((r : ℂ) * star (q u v)) * q u v = ((r * ‖q u v‖ ^ 2 : ℝ) : ℂ) :=
    fun r ↦ by rw [mul_assoc, hmul_conj]; push_cast; ring
  have hcs_sq : ‖q u v‖ ^ 2 ≤ (q u u).re * (q v v).re := by
    by_cases hvz : (q v v).re = 0
    · by_cases huv : q u v = 0
      · simp [huv, hvz]
      · exfalso; have hnorm_pos : 0 < ‖q u v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr huv)
        have hineq := hquad u v (((- (1 + (q u u).re) / (2 * ‖q u v‖ ^ 2) : ℝ) : ℂ) * star (q u v))
        rw [htq _, Complex.ofReal_re, hvz, mul_zero, add_zero] at hineq
        have htr : 2 * ((- (1 + (q u u).re) / (2 * ‖q u v‖ ^ 2)) * ‖q u v‖ ^ 2) =
            - (1 + (q u u).re) := by field_simp [ne_of_gt hnorm_pos]
        linarith
    · have hv_pos : 0 < (q v v).re := lt_of_le_of_ne hv_nonneg (Ne.symm hvz)
      let r : ℝ := - ((q v v).re)⁻¹; have hineq := hquad u v ((r : ℂ) * star (q u v))
      have htnorm : ‖(r : ℂ) * star (q u v)‖ ^ 2 = r ^ 2 * ‖q u v‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow, sq_abs]
      rw [htq r, Complex.ofReal_re, htnorm] at hineq
      have hsimp : 2 * (r * ‖q u v‖ ^ 2) + r ^ 2 * ‖q u v‖ ^ 2 * (q v v).re =
          - (‖q u v‖ ^ 2 / (q v v).re) := by simp only [r]; field_simp [ne_of_gt hv_pos]; ring
      exact (div_le_iff₀ hv_pos).mp (by linarith)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (hcs_sq.trans ((mul_le_mul hu_le hv_le hv_nonneg (sq_nonneg _)).trans_eq (by ring)))

private noncomputable def prodOp (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    (S : Set (X₁ × X₂)) (hS : MeasurableSet S) :
    Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] Completion (H₁ ⊗[ℂ] H₂) :=
  let E := H₁ ⊗[ℂ] H₂
  let K := Completion E
  let B₀_raw : E →ₛₗ[starRingEnd ℂ] E →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ (prodComplexMeasure Q₁ Q₂ u v) S
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp }
  let B₀ : E →SL[starRingEnd ℂ] E →L[ℂ] ℂ :=
    LinearMap.mkContinuous₂ B₀_raw 1 (fun u v ↦ norm_prodComplexMeasure_le Q₁ Q₂ hS u v)
  let B₁_raw : E →ₛₗ[starRingEnd ℂ] (K →L[ℂ] ℂ) :=
    { toFun := fun u ↦ (B₀ u).fromCompletion
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun Ψ ↦
        Completion.induction_on Ψ (isClosed_eq (by fun_prop) (by fun_prop)) (fun _ ↦ by simp)
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun Ψ ↦
        Completion.induction_on Ψ (isClosed_eq (by fun_prop) (by fun_prop)) (fun _ ↦ by simp) }
  let B₁ : E →SL[starRingEnd ℂ] (K →L[ℂ] ℂ) :=
    LinearMap.mkContinuous B₁_raw 1 (fun u ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun Ψ ↦ Completion.induction_on Ψ (isClosed_le (B₀ u).fromCompletion.continuous.norm
        (continuous_const.mul continuous_norm)) fun v ↦ by
          rw [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.fromCompletion_apply_coe,
            Completion.norm_coe]
          exact (B₀ u).le_of_opNorm_le
            ((B₀ u).opNorm_le_bound (by positivity) (norm_prodComplexMeasure_le Q₁ Q₂ hS u)) v)
  (InnerProductSpace.continuousLinearMapOfBilin B₁.fromCompletion).adjoint

private lemma inner_prodOp_coe (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    (S : Set (X₁ × X₂)) (hS : MeasurableSet S) (u v : H₁ ⊗[ℂ] H₂) :
    ⟪(((u : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))),
      prodOp Q₁ Q₂ S hS (((v : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))⟫_ℂ =
      (prodComplexMeasure Q₁ Q₂ u v) S := by
  rw [prodOp, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  simp [ContinuousLinearMap.fromCompletion_apply_coe]

private lemma norm_prodOp_le_one (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    (S : Set (X₁ × X₂)) (hS : MeasurableSet S) : ‖prodOp Q₁ Q₂ S hS‖ ≤ 1 := by
  let K := Completion (H₁ ⊗[ℂ] H₂)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Φ ↦ ?_; rw [one_mul]
  exact Completion.induction_on Φ (isClosed_le (prodOp Q₁ Q₂ S hS).continuous.norm continuous_norm)
    fun v ↦ by
      rw [Completion.norm_coe, ← (InnerProductSpace.toDual ℂ K).norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun Ψ ↦
        Completion.induction_on Ψ (isClosed_le
          (InnerProductSpace.toDual ℂ K (prodOp Q₁ Q₂ S hS (v : K))).continuous.norm
          (continuous_const.mul continuous_norm)) fun u ↦ by
            rw [InnerProductSpace.toDual_apply_apply, norm_inner_symm, inner_prodOp_coe,
              Completion.norm_coe, mul_comm]
            simpa only [one_mul] using norm_prodComplexMeasure_le Q₁ Q₂ hS u v

private lemma prodOp_empty (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂) :
    prodOp Q₁ Q₂ ∅ MeasurableSet.empty = 0 :=
  ext_inner_completion_tmul fun _ _ _ _ ↦ by rw [inner_prodOp_coe]; simp

private lemma prodOp_univ (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂) :
    prodOp Q₁ Q₂ Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ _ :=
  ext_inner_completion_tmul fun x₁ y₁ x₂ y₂ ↦ by
    rw [inner_prodOp_coe, prodComplexMeasure_tmul, ← Set.univ_prod_univ, VectorMeasure.prod_apply,
      ContinuousLinearMap.mul_apply',
      Q₁.polarizedComplexMeasure_apply _ _ Set.univ MeasurableSet.univ,
      Q₂.polarizedComplexMeasure_apply _ _ Set.univ MeasurableSet.univ, Q₁.op_univ, Q₂.op_univ,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      Completion.inner_coe, TensorProduct.inner_tmul]

private lemma isPositive_prodOp (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    (S : Set (X₁ × X₂)) (hS : MeasurableSet S) : (prodOp Q₁ Q₂ S hS).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro Ψ
  induction Ψ using Completion.induction_on with
  | hp =>
    have hcont : Continuous fun x : Completion (H₁ ⊗[ℂ] H₂) ↦ ⟪prodOp Q₁ Q₂ S hS x, x⟫_ℂ :=
      Completion.continuous_inner.comp ((prodOp Q₁ Q₂ S hS).continuous.prodMk continuous_id)
    exact IsClosed.and
      (isClosed_eq (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hcont)) hcont)
      (isClosed_le continuous_const (Complex.continuous_re.comp hcont))
  | ih u =>
    rw [← inner_conj_symm, inner_prodOp_coe]
    obtain ⟨hnonneg, him, _⟩ := prodComplexMeasure_diag_bounds Q₁ Q₂ hS u
    rw [show starRingEnd ℂ ((prodComplexMeasure Q₁ Q₂ u u) S) = (prodComplexMeasure Q₁ Q₂ u u) S
      from Complex.conj_eq_iff_im.mpr him, RCLike.re_eq_complex_re]
    exact ⟨Complex.ext rfl him.symm, hnonneg⟩

private lemma prodOp_finset_biUnion_range
    (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    (f : ℕ → Set (X₁ × X₂)) (hf : ∀ n, MeasurableSet (f n))
    (hdisj : Pairwise (Disjoint on f)) (N : ℕ) :
    (∑ n ∈ Finset.range N, prodOp Q₁ Q₂ (f n) (hf n)) =
      prodOp Q₁ Q₂ (⋃ n ∈ Finset.range N, f n)
        (Finset.measurableSet_biUnion (Finset.range N) fun n _ ↦ hf n) := by
  refine ext_inner_completion_tmul fun x₁ y₁ x₂ y₂ ↦ ?_
  rw [_root_.sum_apply, inner_sum, inner_prodOp_coe,
    VectorMeasure.of_biUnion_finset (fun _ _ _ _ hij ↦ hdisj hij) (fun n _ ↦ hf n)]
  exact Finset.sum_congr rfl fun n _ ↦ inner_prodOp_coe Q₁ Q₂ (f n) (hf n) _ _

private lemma hasSum_inner_prodOp (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    (f : ℕ → Set (X₁ × X₂)) (hf : ∀ n, MeasurableSet (f n))
    (hdisj : Pairwise (Disjoint on f)) (Ψ : Completion (H₁ ⊗[ℂ] H₂)) :
    HasSum (fun n ↦ ⟪Ψ, prodOp Q₁ Q₂ (f n) (hf n) Ψ⟫_ℂ)
      ⟪Ψ, prodOp Q₁ Q₂ (⋃ n, f n) (MeasurableSet.iUnion hf) Ψ⟫_ℂ := by
  let K := Completion (H₁ ⊗[ℂ] H₂); let P := prodOp Q₁ Q₂ (⋃ n, f n) (MeasurableSet.iUnion hf)
  let S_op : ℕ → (K →L[ℂ] K) := fun N ↦ ∑ n ∈ Finset.range N, prodOp Q₁ Q₂ (f n) (hf n)
  have hS_norm : ∀ N, ‖S_op N‖ ≤ 1 := fun N ↦ by
    dsimp only [S_op]; rw [prodOp_finset_biUnion_range Q₁ Q₂ f hf hdisj N]
    exact norm_prodOp_le_one Q₁ Q₂ _ _
  have htendsto : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ⟪Ψ, prodOp Q₁ Q₂ (f n) (hf n) Ψ⟫_ℂ)
      atTop (𝓝 ⟪Ψ, P Ψ⟫_ℂ) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := min 1 (ε / (3 * (2 * ‖Ψ‖ + 2)))
    obtain ⟨u_alg, hu_dist⟩ := Metric.mem_closure_range_iff.mp (Completion.denseRange_coe Ψ) δ
      (lt_min zero_lt_one (div_pos hε (by positivity)))
    rw [dist_eq_norm] at hu_dist
    have hu_norm : ‖(u_alg : K)‖ ≤ ‖Ψ‖ + 1 := by
      have h1 := norm_sub_norm_le (u_alg : K) Ψ; rw [norm_sub_rev] at h1
      linarith [hu_dist.le, min_le_left (1 : ℝ) (ε / (3 * (2 * ‖Ψ‖ + 2)))]
    have hdiff_op : ∀ (T : K →L[ℂ] K), ‖T‖ ≤ 1 →
        ‖⟪Ψ, T Ψ⟫_ℂ - ⟪(u_alg : K), T (u_alg : K)⟫_ℂ‖ ≤ ε / 3 := fun T hT ↦ by
      rw [show ⟪Ψ, T Ψ⟫_ℂ - ⟪(u_alg : K), T (u_alg : K)⟫_ℂ =
        ⟪Ψ - (u_alg : K), T Ψ⟫_ℂ + ⟪(u_alg : K), T (Ψ - (u_alg : K))⟫_ℂ by
        simp only [inner_sub_left, map_sub, inner_sub_right]; ring]
      calc ‖⟪Ψ - (u_alg : K), T Ψ⟫_ℂ + ⟪(u_alg : K), T (Ψ - (u_alg : K))⟫_ℂ‖
            ≤ ‖Ψ - (u_alg : K)‖ * ‖T Ψ‖ + ‖(u_alg : K)‖ * ‖T (Ψ - (u_alg : K))‖ := by
              grw [norm_add_le, norm_inner_le_norm, norm_inner_le_norm]
        _ ≤ ‖Ψ - (u_alg : K)‖ * (1 * ‖Ψ‖) + (‖Ψ‖ + 1) * (1 * ‖Ψ - (u_alg : K)‖) := by
              gcongr; exacts [T.le_of_opNorm_le hT Ψ, T.le_of_opNorm_le hT (Ψ - (u_alg : K))]
        _ ≤ (2 * ‖Ψ‖ + 2) * ‖Ψ - (u_alg : K)‖ := by nlinarith [norm_nonneg (Ψ - (u_alg : K))]
        _ ≤ (2 * ‖Ψ‖ + 2) * (ε / (3 * (2 * ‖Ψ‖ + 2))) :=
              mul_le_mul_of_nonneg_left (hu_dist.le.trans (min_le_right _ _)) (by positivity)
        _ = ε / 3 := by rw [mul_comm 3 _, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
    have halg_sum : HasSum (fun n ↦ ⟪(u_alg : K), prodOp Q₁ Q₂ (f n) (hf n) (u_alg : K)⟫_ℂ)
        ⟪(u_alg : K), P (u_alg : K)⟫_ℂ := by
      dsimp only [P]; simp_rw [inner_prodOp_coe]
      exact (prodComplexMeasure Q₁ Q₂ u_alg u_alg).hasSum_of_disjoint_iUnion hf hdisj
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp halg_sum.tendsto_sum_nat (ε / 3) (by positivity)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hu_close := hN₀ N hN
    simp only [dist_eq_norm, ← inner_sum, ← _root_.sum_apply] at hu_close ⊢
    calc ‖⟪Ψ, S_op N Ψ⟫_ℂ - ⟪Ψ, P Ψ⟫_ℂ‖
          = ‖(⟪Ψ, S_op N Ψ⟫_ℂ - ⟪(u_alg : K), S_op N (u_alg : K)⟫_ℂ) +
              (⟪(u_alg : K), S_op N (u_alg : K)⟫_ℂ - ⟪(u_alg : K), P (u_alg : K)⟫_ℂ) +
              (⟪(u_alg : K), P (u_alg : K)⟫_ℂ - ⟪Ψ, P Ψ⟫_ℂ)‖ := by congr 1; ring
      _ < ε / 3 + ε / 3 + ε / 3 := by
            grw [norm_add_le, norm_add_le]
            rw [norm_sub_rev ⟪(u_alg : K), P (u_alg : K)⟫_ℂ ⟪Ψ, P Ψ⟫_ℂ]
            exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (hdiff_op (S_op N) (hS_norm N))
              hu_close) (hdiff_op P (norm_prodOp_le_one Q₁ Q₂ _ _))
      _ = ε := by ring
  have hre_hasSum : HasSum (fun n ↦ (⟪Ψ, prodOp Q₁ Q₂ (f n) (hf n) Ψ⟫_ℂ).re) (⟪Ψ, P Ψ⟫_ℂ).re :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦
      (isPositive_prodOp Q₁ Q₂ (f n) (hf n)).re_inner_nonneg_right Ψ) _).mpr (by
        have ht := Complex.continuous_re.continuousAt.tendsto.comp htendsto
        simpa only [Function.comp_def, Complex.re_sum, RCLike.re_eq_complex_re] using ht)
  have him_eq : ∀ (S : Set (X₁ × X₂)) (hS : MeasurableSet S),
      ((⟪Ψ, prodOp Q₁ Q₂ S hS Ψ⟫_ℂ).re : ℂ) = ⟪Ψ, prodOp Q₁ Q₂ S hS Ψ⟫_ℂ := fun S hS ↦ by
    have hc := ((ContinuousLinearMap.isPositive_iff_complex (prodOp Q₁ Q₂ S hS)).mp
      (isPositive_prodOp Q₁ Q₂ S hS) Ψ).1
    rw [← (isPositive_prodOp Q₁ Q₂ S hS).inner_left_eq_inner_right Ψ Ψ]; exact hc
  have hofReal : HasSum (fun n ↦ ((⟪Ψ, prodOp Q₁ Q₂ (f n) (hf n) Ψ⟫_ℂ).re : ℂ))
      ((⟪Ψ, P Ψ⟫_ℂ).re : ℂ) := Complex.ofRealCLM.hasSum hre_hasSum
  dsimp only [P] at hofReal; simpa only [him_eq] using hofReal

end ProductConstruction

namespace PosOpValMeasure

section ProductPOVM

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Product POVM** `Q₁ ⊗ Q₂` on `(X₁ × X₂, Σ₁ ⊗ Σ₂)` acting on the completed Hilbert tensor
product `Completion (H₁ ⊗[ℂ] H₂)`. -/
noncomputable def prod (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂) :
    PosOpValMeasure (X₁ × X₂) (Completion (H₁ ⊗[ℂ] H₂)) :=
  PosOpValMeasure.ofWeakCountablyAdditive (prodOp Q₁ Q₂) (prodOp_empty Q₁ Q₂) (prodOp_univ Q₁ Q₂)
    (isPositive_prodOp Q₁ Q₂) (hasSum_inner_prodOp Q₁ Q₂)

/-- On measurable rectangles `A ×ˢ B`, `(Q₁.prod Q₂).op` evaluates to
`(Q₁.op A hA).completionTensor (Q₂.op B hB)`. -/
@[simp] theorem prod_op_prod (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B) :
    (Q₁.prod Q₂).op (A ×ˢ B) (hA.prod hB) =
      ContinuousLinearMap.completionTensor (Q₁.op A hA) (Q₂.op B hB) := by
  refine ext_inner_completion_tmul fun x₁ y₁ x₂ y₂ ↦ ?_
  rw [prod, PosOpValMeasure.ofWeakCountablyAdditive_op, inner_prodOp_coe,
    prodComplexMeasure_prod_eq_inner]

/-- On pure tensors, the polarized complex measure of `Q₁.prod Q₂` equals the product complex
measure of the factor polarized complex measures. -/
theorem polarizedComplexMeasure_prod_coe_tmul
    (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂) (ψ₁ ξ₁ : H₁) (ψ₂ ξ₂ : H₂) :
    (Q₁.prod Q₂).polarizedComplexMeasure
        (((ψ₁ ⊗ₜ[ℂ] ψ₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))
        (((ξ₁ ⊗ₜ[ℂ] ξ₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))) =
      (Q₁.polarizedComplexMeasure ψ₁ ξ₁).prod (Q₂.polarizedComplexMeasure ψ₂ ξ₂)
        (ContinuousLinearMap.mul ℝ ℂ) := by
  ext S hS
  rw [PosOpValMeasure.polarizedComplexMeasure_apply _ _ _ _ hS,
    prod, PosOpValMeasure.ofWeakCountablyAdditive_op, inner_prodOp_coe, prodComplexMeasure_tmul]

/-- Iterated Fubini integral formula for pure-tensor matrix elements of `Q₁.prod Q₂`. -/
theorem inner_prod_op_coe_tmul_eq_integral
    (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    (ψ₁ ξ₁ : H₁) (ψ₂ ξ₂ : H₂) (S : Set (X₁ × X₂)) (hS : MeasurableSet S) :
    ⟪(((ψ₁ ⊗ₜ[ℂ] ψ₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))),
      (Q₁.prod Q₂).op S hS (((ξ₁ ⊗ₜ[ℂ] ξ₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))⟫_ℂ =
      ∫ᵛ x₁, (Q₂.polarizedComplexMeasure ψ₂ ξ₂) (Prod.mk x₁ ⁻¹' S)
        ∂[(ContinuousLinearMap.mul ℝ ℂ).flip; Q₁.polarizedComplexMeasure ψ₁ ξ₁] := by
  rw [← (Q₁.prod Q₂).polarizedComplexMeasure_apply _ _ S hS,
    polarizedComplexMeasure_prod_coe_tmul, VectorMeasure.prod_apply_eq_integral hS]

/-- **Uniqueness of the product POVM.** Any POVM on `X₁ × X₂` acting on
`Completion (H₁ ⊗[ℂ] H₂)` that agrees with
`completionTensor (Q₁.op A hA) (Q₂.op B hB)` on all measurable rectangles equals `Q₁.prod Q₂`. -/
theorem prod_unique (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    (R : PosOpValMeasure (X₁ × X₂) (Completion (H₁ ⊗[ℂ] H₂)))
    (hR : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      R.op (A ×ˢ B) (hA.prod hB) =
        ContinuousLinearMap.completionTensor (Q₁.op A hA) (Q₂.op B hB)) :
    R = Q₁.prod Q₂ := by
  refine PosOpValMeasure.ext fun S hS ↦ ext_inner_completion_tmul fun x₁ y₁ x₂ y₂ ↦ ?_
  have hpol : R.polarizedComplexMeasure (((x₂ ⊗ₜ[ℂ] y₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))
      (((x₁ ⊗ₜ[ℂ] y₁ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))) =
      (Q₁.polarizedComplexMeasure x₂ x₁).prod (Q₂.polarizedComplexMeasure y₂ y₁)
        (ContinuousLinearMap.mul ℝ ℂ) := by
    refine (VectorMeasure.prod_eq_of_forall_apply_prod fun A B hA hB ↦ ?_).symm
    rw [R.polarizedComplexMeasure_apply _ _ (A ×ˢ B) (hA.prod hB), hR A hA B hB,
      ContinuousLinearMap.completionTensor_coe_tmul, Completion.inner_coe,
      TensorProduct.inner_tmul, ContinuousLinearMap.mul_apply',
      Q₁.polarizedComplexMeasure_apply _ _ A hA, Q₂.polarizedComplexMeasure_apply _ _ B hB]
  rw [← R.polarizedComplexMeasure_apply _ _ S hS,
    ← (Q₁.prod Q₂).polarizedComplexMeasure_apply _ _ S hS,
    hpol, polarizedComplexMeasure_prod_coe_tmul]

/-- First coordinate marginal of `Q₁.prod Q₂`:
`((Q₁.prod Q₂).map Prod.fst measurable_fst).op A hA = completionTensor (Q₁.op A hA) (id ℂ H₂)`. -/
theorem prod_map_fst (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    (A : Set X₁) (hA : MeasurableSet A) :
    ((Q₁.prod Q₂).map Prod.fst measurable_fst).op A hA =
      ContinuousLinearMap.completionTensor (Q₁.op A hA) (ContinuousLinearMap.id ℂ H₂) := by
  rw [PosOpValMeasure.map_op, (Q₁.prod Q₂).op_congr
    (by ext ⟨x₁, x₂⟩; simp : Prod.fst ⁻¹' A = A ×ˢ Set.univ) (measurable_fst hA)
    (hA.prod MeasurableSet.univ), prod_op_prod Q₁ Q₂ A hA Set.univ MeasurableSet.univ, Q₂.op_univ]

/-- Second coordinate marginal of `Q₁.prod Q₂`:
`((Q₁.prod Q₂).map Prod.snd measurable_snd).op B hB = completionTensor (id ℂ H₁) (Q₂.op B hB)`. -/
theorem prod_map_snd (Q₁ : PosOpValMeasure X₁ H₁) (Q₂ : PosOpValMeasure X₂ H₂)
    (B : Set X₂) (hB : MeasurableSet B) :
    ((Q₁.prod Q₂).map Prod.snd measurable_snd).op B hB =
      ContinuousLinearMap.completionTensor (ContinuousLinearMap.id ℂ H₁) (Q₂.op B hB) := by
  rw [PosOpValMeasure.map_op, (Q₁.prod Q₂).op_congr
    (by ext ⟨x₁, x₂⟩; simp : Prod.snd ⁻¹' B = Set.univ ×ˢ B) (measurable_snd hB)
    (MeasurableSet.univ.prod hB), prod_op_prod Q₁ Q₂ Set.univ MeasurableSet.univ B hB, Q₁.op_univ]

end ProductPOVM

end PosOpValMeasure

end OperatorDilation
