/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Tactic

/-!
# Tensor-Leg Matrix Calculus, XXZ $R$-Matrices, and RTT Exchange Relations

This module develops reusable $2 \times 2$ matrix tensor-leg operations over arbitrary
(noncommutative) rings and associative algebras, three-leg tensor embeddings and block-matrix
isomorphisms, the constant and spectral-parameter XXZ $R$-matrices and Temperley--Lieb / Hecke
generators over arbitrary fields, and abstract RTT exchange predicates and tensor products.

## Main declarations

* `QuantumGroup.UqGl2.leg1`, `QuantumGroup.UqGl2.leg2`, `QuantumGroup.UqGl2.permMatrix`,
  `QuantumGroup.UqGl2.swapLeg`, `QuantumGroup.UqGl2.tr12`, `QuantumGroup.UqGl2.pMinus`,
  `QuantumGroup.UqGl2.two_mul_tr12_pMinus_mul`: two-leg matrix embeddings, tensor-factor
  permutation, leg-swap involution, trace $\mathrm{tr}_{12}$, and antisymmetric projector $P^-$.
* `QuantumGroup.UqGl2.tensorLeft`, `QuantumGroup.UqGl2.tensorRight`,
  `QuantumGroup.UqGl2.matMulTensor12`, `QuantumGroup.UqGl2.matMulTensor212`,
  `QuantumGroup.UqGl2.leg1_tensorLeft_comm_leg2_tensorRight`: $2 \times 2$ matrices over
  `A ⊗[𝕜] B` and preservation under `AlgHom.mapMatrix` and `TensorProduct.map`.
* `QuantumGroup.UqGl2.embed12`, `QuantumGroup.UqGl2.embed13Mat`, `QuantumGroup.UqGl2.embed23Mat`,
  `QuantumGroup.UqGl2.embed13Pair`, `QuantumGroup.UqGl2.embed23Pair`,
  `QuantumGroup.UqGl2.blockMatrix`, `QuantumGroup.UqGl2.blockMatrixEquiv`: three-leg tensor
  embeddings and the $2 \times 2$ block-matrix algebra isomorphism.
* `QuantumGroup.UqGl2.rMatrix`, `QuantumGroup.UqGl2.rMatrixInv`, `QuantumGroup.UqGl2.rMatrix21`,
  `QuantumGroup.UqGl2.heckeU`, `QuantumGroup.UqGl2.rMatrixSpectral`,
  `QuantumGroup.UqGl2.rMatrixNonSymm`, `QuantumGroup.UqGl2.similMatrix`: canonical XXZ
  $R$-matrices, Yang--Baxter equations (`QuantumGroup.UqGl2.rMatrix_ybe`,
  `QuantumGroup.UqGl2.rMatrixSpectral_ybe`), Hecke / Temperley--Lieb relations
  (`QuantumGroup.UqGl2.heckeU_sq`, `QuantumGroup.UqGl2.heckeU_braid`), and similarity relation
  (`QuantumGroup.UqGl2.rMatrixNonSymm_eq_simil`).
* `QuantumGroup.UqGl2.IsRTTPair`, `QuantumGroup.UqGl2.isRTTPair_iff`,
  `QuantumGroup.UqGl2.IsRTTPair.map`, `QuantumGroup.UqGl2.IsRTTPair.tensor_mul`,
  `QuantumGroup.UqGl2.leg1_diagonal_mul_leg2_diagonal_comm_rMatrix`,
  `QuantumGroup.UqGl2.leg1_diagonal_mul_leg2_diagonal_comm_rMatrixSpectral`: RTT exchange
  relations, tensor-product compatibility, and diagonal conjugation commutation.

## References

* Pascal Baseilhac, *Freidel-Maillet type presentations of $U_q(sl_2)$*, arXiv:2106.11715 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct Matrix

namespace QuantumGroup

namespace UqGl2

/-! ### 1. Two-leg matrix embeddings, permutation, leg swap, trace, and $P^-$ -/

section LegOperations

section LegBasic
variable {A : Type*} [Zero A]

/-- First tensor-leg embedding $K_1 = K \otimes I_2$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
def leg1 (K : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
  Matrix.of fun p q ↦ if p.2 = q.2 then K p.1 q.1 else 0

theorem leg1_def (K : Matrix (Fin 2) (Fin 2) A) :
    leg1 K = Matrix.of fun p q ↦ if p.2 = q.2 then K p.1 q.1 else 0 := rfl

@[simp] theorem leg1_apply (K : Matrix (Fin 2) (Fin 2) A) (p q : Fin 2 × Fin 2) :
    leg1 K p q = if p.2 = q.2 then K p.1 q.1 else 0 := rfl

/-- Second leg embedding $K_2 = I_2 \otimes K$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
def leg2 (K : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
  Matrix.of fun p q ↦ if p.1 = q.1 then K p.2 q.2 else 0

theorem leg2_def (K : Matrix (Fin 2) (Fin 2) A) :
    leg2 K = Matrix.of fun p q ↦ if p.1 = q.1 then K p.2 q.2 else 0 := rfl

@[simp] theorem leg2_apply (K : Matrix (Fin 2) (Fin 2) A) (p q : Fin 2 × Fin 2) :
    leg2 K p q = if p.1 = q.1 then K p.2 q.2 else 0 := rfl

@[simp] theorem leg1_zero : leg1 (0 : Matrix (Fin 2) (Fin 2) A) = 0 := by ext p q; simp

@[simp] theorem leg2_zero : leg2 (0 : Matrix (Fin 2) (Fin 2) A) = 0 := by ext p q; simp

/-- Functoriality of `QuantumGroup.UqGl2.leg1` under zero-preserving maps. -/
theorem leg1_map {B : Type*} [Zero B] (K : Matrix (Fin 2) (Fin 2) A) (f : A → B)
    (hf : f 0 = 0) : leg1 (K.map f) = (leg1 K).map f := by
  ext p q; by_cases h : p.2 = q.2 <;> simp [h, hf]

/-- Functoriality of `QuantumGroup.UqGl2.leg2` under zero-preserving maps. -/
theorem leg2_map {B : Type*} [Zero B] (K : Matrix (Fin 2) (Fin 2) A) (f : A → B)
    (hf : f 0 = 0) : leg2 (K.map f) = (leg2 K).map f := by
  ext p q; by_cases h : p.1 = q.1 <;> simp [h, hf]

end LegBasic

@[simp] theorem leg1_one {A : Type*} [Zero A] [One A] :
    leg1 (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by ext p q; fin_cases p <;> fin_cases q <;> simp

@[simp] theorem leg2_one {A : Type*} [Zero A] [One A] :
    leg2 (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by ext p q; fin_cases p <;> fin_cases q <;> simp

@[simp] theorem leg1_add {A : Type*} [AddZeroClass A] (K L : Matrix (Fin 2) (Fin 2) A) :
    leg1 (K + L) = leg1 K + leg1 L := by ext p q; by_cases h : p.2 = q.2 <;> simp [h]

@[simp] theorem leg2_add {A : Type*} [AddZeroClass A] (K L : Matrix (Fin 2) (Fin 2) A) :
    leg2 (K + L) = leg2 K + leg2 L := by ext p q; by_cases h : p.1 = q.1 <;> simp [h]

@[simp] theorem leg1_neg {A : Type*} [SubNegZeroMonoid A] (K : Matrix (Fin 2) (Fin 2) A) :
    leg1 (-K) = -leg1 K := by ext p q; by_cases h : p.2 = q.2 <;> simp [h]

@[simp] theorem leg2_neg {A : Type*} [SubNegZeroMonoid A] (K : Matrix (Fin 2) (Fin 2) A) :
    leg2 (-K) = -leg2 K := by ext p q; by_cases h : p.1 = q.1 <;> simp [h]

@[simp] theorem leg1_sub {A : Type*} [SubNegZeroMonoid A] (K L : Matrix (Fin 2) (Fin 2) A) :
    leg1 (K - L) = leg1 K - leg1 L := by ext p q; by_cases h : p.2 = q.2 <;> simp [h]

@[simp] theorem leg2_sub {A : Type*} [SubNegZeroMonoid A] (K L : Matrix (Fin 2) (Fin 2) A) :
    leg2 (K - L) = leg2 K - leg2 L := by ext p q; by_cases h : p.1 = q.1 <;> simp [h]

@[simp] theorem leg1_smul {R A : Type*} [Zero A] [SMulZeroClass R A] (c : R)
    (K : Matrix (Fin 2) (Fin 2) A) : leg1 (c • K) = c • leg1 K := by
  ext p q; by_cases h : p.2 = q.2 <;> simp [h]

@[simp] theorem leg2_smul {R A : Type*} [Zero A] [SMulZeroClass R A] (c : R)
    (K : Matrix (Fin 2) (Fin 2) A) : leg2 (c • K) = c • leg2 K := by
  ext p q; by_cases h : p.1 = q.1 <;> simp [h]

section LegMul
variable {A : Type*} [NonUnitalNonAssocSemiring A]

/-- Multiplicativity of `QuantumGroup.UqGl2.leg1`. -/
theorem leg1_mul (K L : Matrix (Fin 2) (Fin 2) A) : leg1 (K * L) = leg1 K * leg1 L := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [leg1_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i₂ <;> fin_cases j₂ <;> simp

/-- Multiplicativity of `QuantumGroup.UqGl2.leg2`. -/
theorem leg2_mul (K L : Matrix (Fin 2) (Fin 2) A) : leg2 (K * L) = leg2 K * leg2 L := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [leg2_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i₁ <;> fin_cases j₁ <;> simp

theorem leg1_mul_leg2_apply (K L : Matrix (Fin 2) (Fin 2) A) (p q : Fin 2 × Fin 2) :
    (leg1 K * leg2 L) p q = K p.1 q.1 * L p.2 q.2 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1_apply, leg2_apply]
  fin_cases p <;> fin_cases q <;> simp

theorem leg2_mul_leg1_apply (K L : Matrix (Fin 2) (Fin 2) A) (p q : Fin 2 × Fin 2) :
    (leg2 L * leg1 K) p q = L p.2 q.2 * K p.1 q.1 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1_apply, leg2_apply]
  fin_cases p <;> fin_cases q <;> simp

/-- First and second leg embeddings commute whenever entries of `K` and `L` commute pairwise. -/
theorem leg1_mul_leg2_eq_leg2_mul_leg1 (K L : Matrix (Fin 2) (Fin 2) A)
    (hcomm : ∀ a b c d, K a b * L c d = L c d * K a b) :
    leg1 K * leg2 L = leg2 L * leg1 K := by
  ext p q; rw [leg1_mul_leg2_apply, leg2_mul_leg1_apply, hcomm]

end LegMul

section SwapAndPerm

/-- Tensor-factor swap involution $M \mapsto M_{21}$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
def swapLeg {A : Type*} (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A := Matrix.of fun p q ↦ M p.swap q.swap

theorem swapLeg_def {A : Type*} (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    swapLeg M = Matrix.of fun p q ↦ M p.swap q.swap := rfl

@[simp] theorem swapLeg_apply {A : Type*} (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)
    (p q : Fin 2 × Fin 2) : swapLeg M p q = M p.swap q.swap := rfl

@[simp] theorem swapLeg_swapLeg {A : Type*} (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    swapLeg (swapLeg M) = M := by ext p q; simp

/-- Functoriality of `QuantumGroup.UqGl2.swapLeg` under arbitrary maps. -/
theorem swapLeg_map {A B : Type*} (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) (f : A → B) :
    swapLeg (M.map f) = (swapLeg M).map f := rfl

@[simp] theorem swapLeg_leg1 {A : Type*} [Zero A] (K : Matrix (Fin 2) (Fin 2) A) :
    swapLeg (leg1 K) = leg2 K := by ext p q; simp

@[simp] theorem swapLeg_leg2 {A : Type*} [Zero A] (K : Matrix (Fin 2) (Fin 2) A) :
    swapLeg (leg2 K) = leg1 K := by ext p q; simp

@[simp] theorem swapLeg_add {A : Type*} [Add A]
    (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    swapLeg (M + N) = swapLeg M + swapLeg N := rfl

@[simp] theorem swapLeg_neg {A : Type*} [Neg A] (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    swapLeg (-M) = -swapLeg M := rfl

@[simp] theorem swapLeg_sub {A : Type*} [Sub A]
    (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    swapLeg (M - N) = swapLeg M - swapLeg N := rfl

@[simp] theorem swapLeg_smul {R A : Type*} [SMul R A] (c : R)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) : swapLeg (c • M) = c • swapLeg M := rfl

/-- Tensor-factor permutation matrix $P$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
def permMatrix {A : Type*} [Zero A] [One A] : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
  Matrix.of fun p q ↦ if p = q.swap then 1 else 0

theorem permMatrix_def {A : Type*} [Zero A] [One A] :
    (permMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) =
      Matrix.of fun p q ↦ if p = q.swap then 1 else 0 := rfl

@[simp] theorem permMatrix_apply {A : Type*} [Zero A] [One A] (p q : Fin 2 × Fin 2) :
    (permMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) p q =
      if p = q.swap then 1 else 0 := rfl

@[simp] theorem swapLeg_one {A : Type*} [Zero A] [One A] :
    swapLeg (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) = 1 := by
  ext p q; simp [Matrix.one_apply, Prod.swap_injective.eq_iff]

section PermMul
variable {A : Type*} [NonAssocSemiring A]

/-- Left multiplication by `QuantumGroup.UqGl2.permMatrix` swaps row indices. -/
theorem permMatrix_mul_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)
    (p q : Fin 2 × Fin 2) :
    ((permMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) * M) p q = M p.swap q := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, permMatrix_apply]
  fin_cases p <;> simp

/-- Right multiplication by `QuantumGroup.UqGl2.permMatrix` swaps column indices. -/
theorem mul_permMatrix_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)
    (p q : Fin 2 × Fin 2) :
    (M * (permMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)) p q = M p q.swap := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, permMatrix_apply]
  fin_cases q <;> simp

@[simp] theorem permMatrix_mul_self :
    (permMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) * permMatrix = 1 := by
  ext p q; rw [permMatrix_mul_apply, permMatrix_apply, Matrix.one_apply]
  simp [Prod.swap_injective.eq_iff]

end PermMul

section SwapPermSemiring
variable {A : Type*} [Semiring A]

/-- Characterization of `QuantumGroup.UqGl2.swapLeg` as $M_{21} = P M P$. -/
theorem swapLeg_eq_permMatrix_mul (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    swapLeg M = permMatrix * M * permMatrix := by
  ext p q; rw [swapLeg_apply, mul_permMatrix_apply, permMatrix_mul_apply]

/-- Multiplicativity of `QuantumGroup.UqGl2.swapLeg`. -/
theorem swapLeg_mul (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    swapLeg (M * N) = swapLeg M * swapLeg N := by
  simp only [swapLeg_eq_permMatrix_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (permMatrix : Matrix _ _ A) permMatrix, permMatrix_mul_self,
    Matrix.one_mul]

/-- Intertwining `permMatrix * leg1 K = leg2 K * permMatrix`. -/
theorem permMatrix_mul_leg1 (K : Matrix (Fin 2) (Fin 2) A) :
    permMatrix * leg1 K = leg2 K * permMatrix := by
  rw [← swapLeg_leg1 K, swapLeg_eq_permMatrix_mul, Matrix.mul_assoc, permMatrix_mul_self,
    Matrix.mul_one]

/-- Intertwining `permMatrix * leg2 K = leg1 K * permMatrix`. -/
theorem permMatrix_mul_leg2 (K : Matrix (Fin 2) (Fin 2) A) :
    permMatrix * leg2 K = leg1 K * permMatrix := by
  rw [← swapLeg_leg2 K, swapLeg_eq_permMatrix_mul, Matrix.mul_assoc, permMatrix_mul_self,
    Matrix.mul_one]

end SwapPermSemiring

end SwapAndPerm

section TraceAndPMinus

/-- Total matrix trace $\mathrm{tr}_{12}(M) = \sum_{p} M_{p,p}$ over
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
def tr12 {A : Type*} [AddCommMonoid A] (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) : A :=
  ∑ p : Fin 2 × Fin 2, M p p

theorem tr12_def {A : Type*} [AddCommMonoid A] (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    tr12 M = ∑ p : Fin 2 × Fin 2, M p p := rfl

@[simp] theorem tr12_zero {A : Type*} [AddCommMonoid A] :
    tr12 (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) = 0 := by simp [tr12]

@[simp] theorem tr12_add {A : Type*} [AddCommMonoid A]
    (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    tr12 (M + N) = tr12 M + tr12 N := by simp [tr12, Finset.sum_add_distrib]

@[simp] theorem tr12_smul {R A : Type*} [Monoid R] [AddCommMonoid A] [DistribMulAction R A]
    (c : R) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    tr12 (c • M) = c • tr12 M := by simp [tr12, Finset.smul_sum]

/-- Preservation of `QuantumGroup.UqGl2.tr12` under additive monoid homomorphisms. -/
theorem tr12_map {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) (f : A →+ B) :
    tr12 (M.map f) = f (tr12 M) := by simp [tr12, map_sum]

/-- Explicit expansion of $\mathrm{tr}_{12}((1 - P) M)$ over an arbitrary ring. -/
theorem tr12_one_sub_permMatrix_mul {A : Type*} [Ring A]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    tr12 ((1 - permMatrix) * M) =
      M (0, 1) (0, 1) - M (1, 0) (0, 1) - M (0, 1) (1, 0) + M (1, 0) (1, 0) := by
  simp only [tr12_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, permMatrix_mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Prod.swap_prod_mk]
  abel

/-- Antisymmetric projector $P^- = \frac{1}{2}(I - P)$ over a field `𝕜`. -/
def pMinus (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  (2 : 𝕜)⁻¹ • (1 - permMatrix)

theorem pMinus_def (𝕜 : Type*) [Field 𝕜] : pMinus 𝕜 = (2 : 𝕜)⁻¹ • (1 - permMatrix) := rfl

@[simp] theorem pMinus_apply (𝕜 : Type*) [Field 𝕜] (p q : Fin 2 × Fin 2) :
    pMinus 𝕜 p q = (2 : 𝕜)⁻¹ * ((if p = q then 1 else 0) - if p = q.swap then 1 else 0) := rfl

/-- Idempotence $(P^-)^2 = P^-$ when $\mathrm{char}(\Bbbk) \ne 2$. -/
theorem pMinus_mul_self (𝕜 : Type*) [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) :
    pMinus 𝕜 * pMinus 𝕜 = pMinus 𝕜 := by
  ext p q; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases p <;> fin_cases q <;> simp <;> field_simp <;> ring

/-- Explicit formula for $2\,\mathrm{tr}_{12}(P^- M)$ for matrices over any `𝕜`-algebra `A` when
$(2 : \Bbbk) \ne 0$. -/
theorem two_mul_tr12_pMinus_mul {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    (h2 : (2 : 𝕜) ≠ 0) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    (2 : A) * tr12 ((algebraMap 𝕜 A).mapMatrix (pMinus 𝕜) * M) =
      M (0, 1) (0, 1) - M (1, 0) (0, 1) - M (0, 1) (1, 0) + M (1, 0) (1, 0) := by
  have hmap : (algebraMap 𝕜 A).mapMatrix (pMinus 𝕜) =
      (2 : 𝕜)⁻¹ • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) - permMatrix) := by
    ext p q
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, pMinus_apply, map_mul, map_sub,
      Algebra.smul_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, permMatrix_apply]
    by_cases hpq : p = q <;> by_cases hps : p = q.swap <;> simp [hpq, hps]
  have h2A : (2 : A) * algebraMap 𝕜 A (2 : 𝕜)⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap 𝕜 A) 2, ← map_mul, mul_inv_cancel₀ h2, map_one]
  rw [hmap, Matrix.smul_mul, tr12_smul, Algebra.smul_def, ← mul_assoc, h2A, one_mul,
    tr12_one_sub_permMatrix_mul]

/-- Explicit scalar formula for $2\,\mathrm{tr}_{12}(P^- M)$ over a field `𝕜` when
$(2 : \Bbbk) \ne 0$. -/
theorem two_mul_tr12_pMinus_mul_self {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    (2 : 𝕜) * tr12 (pMinus 𝕜 * M) =
      M (0, 1) (0, 1) - M (1, 0) (0, 1) - M (0, 1) (1, 0) + M (1, 0) (1, 0) := by
  simpa using two_mul_tr12_pMinus_mul (𝕜 := 𝕜) (A := 𝕜) h2 M

end TraceAndPMinus

end LegOperations

/-! ### 2. Tensor-product matrix operations on `A ⊗[𝕜] B` -/

section TensorProductMatrices

section DefsAndBasic
variable {𝕜 A B : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
  [Semiring B] [Algebra 𝕜 B]

/-- Embed a $2 \times 2$ matrix over `A` into $M_2(A \otimes_{\Bbbk} B)$ via
$M_{ij} \mapsto M_{ij} \otimes 1$. -/
def tensorLeft (M : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B) :=
  Matrix.of fun i j ↦ M i j ⊗ₜ[𝕜] (1 : B)

theorem tensorLeft_def (M : Matrix (Fin 2) (Fin 2) A) :
    (tensorLeft M : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      Matrix.of fun i j ↦ M i j ⊗ₜ[𝕜] (1 : B) := rfl

@[simp] theorem tensorLeft_apply (M : Matrix (Fin 2) (Fin 2) A) (i j : Fin 2) :
    (tensorLeft M : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) i j = M i j ⊗ₜ[𝕜] (1 : B) := rfl

/-- Embed a $2 \times 2$ matrix over `B` into $M_2(A \otimes_{\Bbbk} B)$ via
$M_{ij} \mapsto 1 \otimes M_{ij}$. -/
def tensorRight (M : Matrix (Fin 2) (Fin 2) B) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B) :=
  Matrix.of fun i j ↦ (1 : A) ⊗ₜ[𝕜] M i j

theorem tensorRight_def (M : Matrix (Fin 2) (Fin 2) B) :
    (tensorRight M : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      Matrix.of fun i j ↦ (1 : A) ⊗ₜ[𝕜] M i j := rfl

@[simp] theorem tensorRight_apply (M : Matrix (Fin 2) (Fin 2) B) (i j : Fin 2) :
    (tensorRight M : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) i j = (1 : A) ⊗ₜ[𝕜] M i j := rfl

/-- Identification of `QuantumGroup.UqGl2.tensorLeft` with `AlgHom.mapMatrix includeLeft`. -/
theorem tensorLeft_eq_includeLeft_mapMatrix (M : Matrix (Fin 2) (Fin 2) A) :
    (tensorLeft M : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      (Algebra.TensorProduct.includeLeft : A →ₐ[𝕜] A ⊗[𝕜] B).mapMatrix M := rfl

/-- Identification of `QuantumGroup.UqGl2.tensorRight` with `AlgHom.mapMatrix includeRight`. -/
theorem tensorRight_eq_includeRight_mapMatrix (M : Matrix (Fin 2) (Fin 2) B) :
    (tensorRight M : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B).mapMatrix M := rfl

@[simp] theorem tensorLeft_one :
    (tensorLeft (1 : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) = 1 :=
  (Algebra.TensorProduct.includeLeft : A →ₐ[𝕜] A ⊗[𝕜] B).mapMatrix.map_one

@[simp] theorem tensorRight_one :
    (tensorRight (1 : Matrix (Fin 2) (Fin 2) B) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) = 1 :=
  (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B).mapMatrix.map_one

@[simp] theorem tensorLeft_add (M N : Matrix (Fin 2) (Fin 2) A) :
    (tensorLeft (M + N) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) = tensorLeft M + tensorLeft N :=
  (Algebra.TensorProduct.includeLeft : A →ₐ[𝕜] A ⊗[𝕜] B).mapMatrix.map_add M N

@[simp] theorem tensorRight_add (M N : Matrix (Fin 2) (Fin 2) B) :
    (tensorRight (M + N) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      tensorRight M + tensorRight N :=
  (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B).mapMatrix.map_add M N

@[simp] theorem tensorLeft_mul (M N : Matrix (Fin 2) (Fin 2) A) :
    (tensorLeft (M * N) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) = tensorLeft M * tensorLeft N :=
  (Algebra.TensorProduct.includeLeft : A →ₐ[𝕜] A ⊗[𝕜] B).mapMatrix.map_mul M N

@[simp] theorem tensorRight_mul (M N : Matrix (Fin 2) (Fin 2) B) :
    (tensorRight (M * N) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      tensorRight M * tensorRight N :=
  (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B).mapMatrix.map_mul M N

@[simp] theorem tensorLeft_smul (c : 𝕜) (M : Matrix (Fin 2) (Fin 2) A) :
    (tensorLeft (c • M) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) = c • tensorLeft M :=
  map_smul (Algebra.TensorProduct.includeLeft : A →ₐ[𝕜] A ⊗[𝕜] B).mapMatrix c M

@[simp] theorem tensorRight_smul (c : 𝕜) (M : Matrix (Fin 2) (Fin 2) B) :
    (tensorRight (c • M) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) = c • tensorRight M :=
  map_smul (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B).mapMatrix c M

/-- Tensor-product matrix product $T_{[1]} T'_{[2]}$ with entries
$\sum_{k=0}^{1} T_{ik} \otimes T'_{kj}$. -/
def matMulTensor12 (T : Matrix (Fin 2) (Fin 2) A) (T' : Matrix (Fin 2) (Fin 2) B) :
    Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B) :=
  Matrix.of fun i j ↦ ∑ k : Fin 2, T i k ⊗ₜ[𝕜] T' k j

theorem matMulTensor12_def (T : Matrix (Fin 2) (Fin 2) A) (T' : Matrix (Fin 2) (Fin 2) B) :
    (matMulTensor12 T T' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      Matrix.of fun i j ↦ ∑ k : Fin 2, T i k ⊗ₜ[𝕜] T' k j := rfl

@[simp] theorem matMulTensor12_apply (T : Matrix (Fin 2) (Fin 2) A)
    (T' : Matrix (Fin 2) (Fin 2) B) (i j : Fin 2) :
    (matMulTensor12 T T' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) i j =
      ∑ k : Fin 2, T i k ⊗ₜ[𝕜] T' k j := rfl

/-- Three-factor tensor-product matrix product $T_{[2]} T'_{[1]} T''_{[2]}$ with entries
$\sum_{k, l} T'_{kl} \otimes (T_{ik} T''_{lj})$. -/
def matMulTensor212 (T : Matrix (Fin 2) (Fin 2) B) (T' : Matrix (Fin 2) (Fin 2) A)
    (T'' : Matrix (Fin 2) (Fin 2) B) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B) :=
  Matrix.of fun i j ↦ ∑ k : Fin 2, ∑ l : Fin 2, T' k l ⊗ₜ[𝕜] (T i k * T'' l j)

theorem matMulTensor212_def (T : Matrix (Fin 2) (Fin 2) B) (T' : Matrix (Fin 2) (Fin 2) A)
    (T'' : Matrix (Fin 2) (Fin 2) B) :
    (matMulTensor212 T T' T'' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      Matrix.of fun i j ↦ ∑ k : Fin 2, ∑ l : Fin 2, T' k l ⊗ₜ[𝕜] (T i k * T'' l j) := rfl

@[simp] theorem matMulTensor212_apply (T : Matrix (Fin 2) (Fin 2) B)
    (T' : Matrix (Fin 2) (Fin 2) A) (T'' : Matrix (Fin 2) (Fin 2) B) (i j : Fin 2) :
    (matMulTensor212 T T' T'' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) i j =
      ∑ k : Fin 2, ∑ l : Fin 2, T' k l ⊗ₜ[𝕜] (T i k * T'' l j) := rfl

/-- Factorization `matMulTensor12 T T' = tensorLeft T * tensorRight T'`. -/
theorem matMulTensor12_eq_tensorLeft_mul_tensorRight (T : Matrix (Fin 2) (Fin 2) A)
    (T' : Matrix (Fin 2) (Fin 2) B) :
    (matMulTensor12 T T' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) = tensorLeft T * tensorRight T' := by
  ext i j; simp [Matrix.mul_apply]

/-- Factorization `matMulTensor212 T T' T'' = tensorRight T * tensorLeft T' * tensorRight T''`. -/
theorem matMulTensor212_eq_tensorRight_mul_tensorLeft_mul_tensorRight
    (T : Matrix (Fin 2) (Fin 2) B) (T' : Matrix (Fin 2) (Fin 2) A)
    (T'' : Matrix (Fin 2) (Fin 2) B) :
    (matMulTensor212 T T' T'' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      tensorRight T * tensorLeft T' * tensorRight T'' := by
  ext i j
  simp only [matMulTensor212_apply, Matrix.mul_apply, tensorRight_apply, tensorLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Left multiplication of `matMulTensor12` by `tensorLeft`. -/
theorem tensorLeft_mul_matMulTensor12 (T₁ T₂ : Matrix (Fin 2) (Fin 2) A)
    (T' : Matrix (Fin 2) (Fin 2) B) :
    (tensorLeft T₁ : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) * matMulTensor12 T₂ T' =
      matMulTensor12 (T₁ * T₂) T' := by
  rw [matMulTensor12_eq_tensorLeft_mul_tensorRight,
    matMulTensor12_eq_tensorLeft_mul_tensorRight, ← Matrix.mul_assoc, ← tensorLeft_mul]

/-- Right multiplication of `matMulTensor12` by `tensorRight`. -/
theorem matMulTensor12_mul_tensorRight (T : Matrix (Fin 2) (Fin 2) A)
    (T₁' T₂' : Matrix (Fin 2) (Fin 2) B) :
    (matMulTensor12 T T₁' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) * tensorRight T₂' =
      matMulTensor12 T (T₁' * T₂') := by
  rw [matMulTensor12_eq_tensorLeft_mul_tensorRight,
    matMulTensor12_eq_tensorLeft_mul_tensorRight, Matrix.mul_assoc, ← tensorRight_mul]

/-- First-leg `tensorLeft T` commutes with second-leg `tensorRight T'`. -/
theorem leg1_tensorLeft_comm_leg2_tensorRight (T : Matrix (Fin 2) (Fin 2) A)
    (T' : Matrix (Fin 2) (Fin 2) B) :
    leg1 (tensorLeft T : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) *
        leg2 (tensorRight T' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      leg2 (tensorRight T' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) *
        leg1 (tensorLeft T : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) :=
  leg1_mul_leg2_eq_leg2_mul_leg1 _ _ fun a b c d ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- First-leg `tensorRight T'` commutes with second-leg `tensorLeft T`. -/
theorem leg1_tensorRight_comm_leg2_tensorLeft (T' : Matrix (Fin 2) (Fin 2) B)
    (T : Matrix (Fin 2) (Fin 2) A) :
    leg1 (tensorRight T' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) *
        leg2 (tensorLeft T : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      leg2 (tensorLeft T : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) *
        leg1 (tensorRight T' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) :=
  leg1_mul_leg2_eq_leg2_mul_leg1 _ _ fun a b c d ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Tensor-factor separation in `leg1 (matMulTensor12 T₁ T₁') * leg2 (matMulTensor12 T₂ T₂')`. -/
theorem leg1_matMulTensor12_mul_leg2 (T₁ T₂ : Matrix (Fin 2) (Fin 2) A)
    (T₁' T₂' : Matrix (Fin 2) (Fin 2) B) :
    leg1 (matMulTensor12 T₁ T₁' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) *
        leg2 (matMulTensor12 T₂ T₂' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      leg1 (tensorLeft T₁ : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) *
        leg2 (tensorLeft T₂ : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) *
        leg1 (tensorRight T₁' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) *
        leg2 (tensorRight T₂' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) := by
  rw [matMulTensor12_eq_tensorLeft_mul_tensorRight,
    matMulTensor12_eq_tensorLeft_mul_tensorRight, leg1_mul, leg2_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (leg1 (tensorRight T₁' : Matrix _ _ (A ⊗[𝕜] B))),
    leg1_tensorRight_comm_leg2_tensorLeft, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

end DefsAndBasic

section Preservation
variable {𝕜 A B C D : Type*} [CommSemiring 𝕜]
  [Semiring A] [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B]
  [Semiring C] [Algebra 𝕜 C] [Semiring D] [Algebra 𝕜 D]

/-- Action of `φ : A ⊗[𝕜] B →ₐ[𝕜] C` on `QuantumGroup.UqGl2.tensorLeft`. -/
theorem algHom_mapMatrix_tensorLeft (φ : A ⊗[𝕜] B →ₐ[𝕜] C) (T : Matrix (Fin 2) (Fin 2) A) :
    φ.mapMatrix (tensorLeft T) = (φ.comp Algebra.TensorProduct.includeLeft).mapMatrix T := by
  ext i j; simp

/-- Action of `φ : A ⊗[𝕜] B →ₐ[𝕜] C` on `QuantumGroup.UqGl2.tensorRight`. -/
theorem algHom_mapMatrix_tensorRight (φ : A ⊗[𝕜] B →ₐ[𝕜] C) (T : Matrix (Fin 2) (Fin 2) B) :
    φ.mapMatrix (tensorRight T) =
      (φ.comp (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B)).mapMatrix T := by
  ext i j; simp

/-- Preservation of `QuantumGroup.UqGl2.matMulTensor12` under `AlgHom.mapMatrix`. -/
theorem algHom_mapMatrix_matMulTensor12 (φ : A ⊗[𝕜] B →ₐ[𝕜] C)
    (T : Matrix (Fin 2) (Fin 2) A) (T' : Matrix (Fin 2) (Fin 2) B) :
    φ.mapMatrix (matMulTensor12 T T') =
      (φ.comp Algebra.TensorProduct.includeLeft).mapMatrix T *
        (φ.comp (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B)).mapMatrix T' := by
  rw [matMulTensor12_eq_tensorLeft_mul_tensorRight, map_mul, algHom_mapMatrix_tensorLeft,
    algHom_mapMatrix_tensorRight]

/-- Preservation of `QuantumGroup.UqGl2.matMulTensor212` under `AlgHom.mapMatrix`. -/
theorem algHom_mapMatrix_matMulTensor212 (φ : A ⊗[𝕜] B →ₐ[𝕜] C)
    (T : Matrix (Fin 2) (Fin 2) B) (T' : Matrix (Fin 2) (Fin 2) A)
    (T'' : Matrix (Fin 2) (Fin 2) B) :
    φ.mapMatrix (matMulTensor212 T T' T'') =
      (φ.comp (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B)).mapMatrix T *
        (φ.comp Algebra.TensorProduct.includeLeft).mapMatrix T' *
        (φ.comp (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B)).mapMatrix T'' := by
  rw [matMulTensor212_eq_tensorRight_mul_tensorLeft_mul_tensorRight, map_mul, map_mul,
    algHom_mapMatrix_tensorRight, algHom_mapMatrix_tensorLeft, algHom_mapMatrix_tensorRight]

/-- Functoriality of `QuantumGroup.UqGl2.tensorLeft` under `TensorProduct.map`. -/
theorem tensorProduct_map_tensorLeft (f : A →ₐ[𝕜] C) (g : B →ₐ[𝕜] D)
    (T : Matrix (Fin 2) (Fin 2) A) :
    (TensorProduct.map f.toLinearMap g.toLinearMap).mapMatrix
        (tensorLeft T : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      tensorLeft (f.mapMatrix T) := by ext i j; simp

/-- Functoriality of `QuantumGroup.UqGl2.tensorRight` under `TensorProduct.map`. -/
theorem tensorProduct_map_tensorRight (f : A →ₐ[𝕜] C) (g : B →ₐ[𝕜] D)
    (T : Matrix (Fin 2) (Fin 2) B) :
    (TensorProduct.map f.toLinearMap g.toLinearMap).mapMatrix
        (tensorRight T : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      tensorRight (g.mapMatrix T) := by ext i j; simp

/-- Functoriality of `QuantumGroup.UqGl2.matMulTensor12` under `TensorProduct.map`. -/
theorem tensorProduct_map_matMulTensor12 (f : A →ₐ[𝕜] C) (g : B →ₐ[𝕜] D)
    (T : Matrix (Fin 2) (Fin 2) A) (T' : Matrix (Fin 2) (Fin 2) B) :
    (TensorProduct.map f.toLinearMap g.toLinearMap).mapMatrix
        (matMulTensor12 T T' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      matMulTensor12 (f.mapMatrix T) (g.mapMatrix T') := by ext i j; simp

/-- Functoriality of `QuantumGroup.UqGl2.matMulTensor212` under `TensorProduct.map`. -/
theorem tensorProduct_map_matMulTensor212 (f : A →ₐ[𝕜] C) (g : B →ₐ[𝕜] D)
    (T : Matrix (Fin 2) (Fin 2) B) (T' : Matrix (Fin 2) (Fin 2) A)
    (T'' : Matrix (Fin 2) (Fin 2) B) :
    (TensorProduct.map f.toLinearMap g.toLinearMap).mapMatrix
        (matMulTensor212 T T' T'' : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
      matMulTensor212 (g.mapMatrix T) (f.mapMatrix T') (g.mapMatrix T'') := by ext i j; simp

end Preservation

end TensorProductMatrices

/-! ### 3. Three-leg embeddings and $2 \times 2$ block-matrix isomorphism -/

section ThreeLegEmbeddings

section EmbedZero
variable {A ι : Type*} [Zero A]

/-- Embedding of a $(2 \times 2)$-leg operator on legs $(1, 2)$ of `Fin 2 × Fin 2 × ι`. -/
def embed12 [DecidableEq ι] (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    Matrix (Fin 2 × Fin 2 × ι) (Fin 2 × Fin 2 × ι) A :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0

theorem embed12_def [DecidableEq ι] (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    (embed12 M : Matrix (Fin 2 × Fin 2 × ι) (Fin 2 × Fin 2 × ι) A) =
      Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0 := rfl

@[simp] theorem embed12_apply [DecidableEq ι] (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)
    (p q : Fin 2 × Fin 2 × ι) :
    embed12 M p q = if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0 := rfl

/-- Embedding of a matrix on `Fin 2 × ι` into legs $(1, 3)$ of `Fin 2 × Fin 2 × ι`. -/
def embed13Mat (K : Matrix (Fin 2 × ι) (Fin 2 × ι) A) :
    Matrix (Fin 2 × Fin 2 × ι) (Fin 2 × Fin 2 × ι) A :=
  Matrix.of fun p q ↦ if p.2.1 = q.2.1 then K (p.1, p.2.2) (q.1, q.2.2) else 0

theorem embed13Mat_def (K : Matrix (Fin 2 × ι) (Fin 2 × ι) A) :
    embed13Mat K =
      Matrix.of fun p q ↦ if p.2.1 = q.2.1 then K (p.1, p.2.2) (q.1, q.2.2) else 0 := rfl

@[simp] theorem embed13Mat_apply (K : Matrix (Fin 2 × ι) (Fin 2 × ι) A)
    (p q : Fin 2 × Fin 2 × ι) :
    embed13Mat K p q = if p.2.1 = q.2.1 then K (p.1, p.2.2) (q.1, q.2.2) else 0 := rfl

/-- Embedding of a matrix on `Fin 2 × ι` into legs $(2, 3)$ of `Fin 2 × Fin 2 × ι`. -/
def embed23Mat (K : Matrix (Fin 2 × ι) (Fin 2 × ι) A) :
    Matrix (Fin 2 × Fin 2 × ι) (Fin 2 × Fin 2 × ι) A :=
  Matrix.of fun p q ↦ if p.1 = q.1 then K p.2 q.2 else 0

theorem embed23Mat_def (K : Matrix (Fin 2 × ι) (Fin 2 × ι) A) :
    embed23Mat K = Matrix.of fun p q ↦ if p.1 = q.1 then K p.2 q.2 else 0 := rfl

@[simp] theorem embed23Mat_apply (K : Matrix (Fin 2 × ι) (Fin 2 × ι) A)
    (p q : Fin 2 × Fin 2 × ι) :
    embed23Mat K p q = if p.1 = q.1 then K p.2 q.2 else 0 := rfl

/-- Embedding of a $(2 \times 2)$-leg matrix into legs $(1, 3)$ of `Fin 2 × Fin 2 × Fin 2`. -/
def embed13Pair (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) A := embed13Mat M

theorem embed13Pair_def (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    embed13Pair M = embed13Mat M := rfl

@[simp] theorem embed13Pair_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)
    (p q : Fin 2 × Fin 2 × Fin 2) :
    embed13Pair M p q = if p.2.1 = q.2.1 then M (p.1, p.2.2) (q.1, q.2.2) else 0 := rfl

/-- Embedding of a $(2 \times 2)$-leg matrix into legs $(2, 3)$ of `Fin 2 × Fin 2 × Fin 2`. -/
def embed23Pair (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) A := embed23Mat M

theorem embed23Pair_def (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    embed23Pair M = embed23Mat M := rfl

@[simp] theorem embed23Pair_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)
    (p q : Fin 2 × Fin 2 × Fin 2) :
    embed23Pair M p q = if p.1 = q.1 then M p.2 q.2 else 0 := rfl

/-- Functoriality of `QuantumGroup.UqGl2.embed12` under zero-preserving maps. -/
theorem embed12_map [DecidableEq ι] {B : Type*} [Zero B]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) (f : A → B) (hf : f 0 = 0) :
    (embed12 (M.map f) : Matrix (Fin 2 × Fin 2 × ι) (Fin 2 × Fin 2 × ι) B) =
      (embed12 M).map f := by ext p q; by_cases h : p.2.2 = q.2.2 <;> simp [h, hf]

/-- Functoriality of `QuantumGroup.UqGl2.embed13Mat` under zero-preserving maps. -/
theorem embed13Mat_map {B : Type*} [Zero B] (K : Matrix (Fin 2 × ι) (Fin 2 × ι) A)
    (f : A → B) (hf : f 0 = 0) : embed13Mat (K.map f) = (embed13Mat K).map f := by
  ext p q; by_cases h : p.2.1 = q.2.1 <;> simp [h, hf]

/-- Functoriality of `QuantumGroup.UqGl2.embed23Mat` under zero-preserving maps. -/
theorem embed23Mat_map {B : Type*} [Zero B] (K : Matrix (Fin 2 × ι) (Fin 2 × ι) A)
    (f : A → B) (hf : f 0 = 0) : embed23Mat (K.map f) = (embed23Mat K).map f := by
  ext p q; by_cases h : p.1 = q.1 <;> simp [h, hf]

end EmbedZero

@[simp] theorem embed12_one {A ι : Type*} [Zero A] [One A] [DecidableEq ι] :
    (embed12 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
      Matrix (Fin 2 × Fin 2 × ι) (Fin 2 × Fin 2 × ι) A) = 1 := by
  ext ⟨i₁, i₂, a⟩ ⟨j₁, j₂, b⟩; by_cases hab : a = b <;> by_cases h1 : i₁ = j₁ <;>
    by_cases h2 : i₂ = j₂ <;> simp [Matrix.one_apply, hab, h1, h2]

@[simp] theorem embed13Mat_one {A ι : Type*} [Zero A] [One A] [DecidableEq ι] :
    embed13Mat (1 : Matrix (Fin 2 × ι) (Fin 2 × ι) A) = 1 := by
  ext ⟨i₁, i₂, a⟩ ⟨j₁, j₂, b⟩; by_cases h2 : i₂ = j₂ <;> by_cases h1 : i₁ = j₁ <;>
    by_cases hab : a = b <;> simp [Matrix.one_apply, h2, h1, hab]

@[simp] theorem embed23Mat_one {A ι : Type*} [Zero A] [One A] [DecidableEq ι] :
    embed23Mat (1 : Matrix (Fin 2 × ι) (Fin 2 × ι) A) = 1 := by
  ext ⟨i₁, i₂, a⟩ ⟨j₁, j₂, b⟩; by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    by_cases hab : a = b <;> simp [Matrix.one_apply, h1, h2, hab]

@[simp] theorem embed12_add {A ι : Type*} [AddZeroClass A] [DecidableEq ι]
    (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    (embed12 (M + N) : Matrix (Fin 2 × Fin 2 × ι) (Fin 2 × Fin 2 × ι) A) =
      embed12 M + embed12 N := by ext p q; by_cases h : p.2.2 = q.2.2 <;> simp [h]

@[simp] theorem embed13Mat_add {A ι : Type*} [AddZeroClass A]
    (K L : Matrix (Fin 2 × ι) (Fin 2 × ι) A) :
    embed13Mat (K + L) = embed13Mat K + embed13Mat L := by
  ext p q; by_cases h : p.2.1 = q.2.1 <;> simp [h]

@[simp] theorem embed23Mat_add {A ι : Type*} [AddZeroClass A]
    (K L : Matrix (Fin 2 × ι) (Fin 2 × ι) A) :
    embed23Mat (K + L) = embed23Mat K + embed23Mat L := by
  ext p q; by_cases h : p.1 = q.1 <;> simp [h]

@[simp] theorem embed12_smul {R A ι : Type*} [Zero A] [SMulZeroClass R A] [DecidableEq ι]
    (c : R) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    (embed12 (c • M) : Matrix (Fin 2 × Fin 2 × ι) (Fin 2 × Fin 2 × ι) A) = c • embed12 M := by
  ext p q; by_cases h : p.2.2 = q.2.2 <;> simp [h]

@[simp] theorem embed13Mat_smul {R A ι : Type*} [Zero A] [SMulZeroClass R A]
    (c : R) (K : Matrix (Fin 2 × ι) (Fin 2 × ι) A) :
    embed13Mat (c • K) = c • embed13Mat K := by ext p q; by_cases h : p.2.1 = q.2.1 <;> simp [h]

@[simp] theorem embed23Mat_smul {R A ι : Type*} [Zero A] [SMulZeroClass R A]
    (c : R) (K : Matrix (Fin 2 × ι) (Fin 2 × ι) A) :
    embed23Mat (c • K) = c • embed23Mat K := by ext p q; by_cases h : p.1 = q.1 <;> simp [h]

section EmbedMul
variable {A ι : Type*} [NonUnitalNonAssocSemiring A] [Fintype ι]

/-- Multiplicativity of `QuantumGroup.UqGl2.embed12`. -/
theorem embed12_mul [DecidableEq ι] (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    (embed12 (M * N) : Matrix (Fin 2 × Fin 2 × ι) (Fin 2 × Fin 2 × ι) A) =
      embed12 M * embed12 N := by
  ext ⟨i₁, i₂, a⟩ ⟨j₁, j₂, b⟩
  simp only [embed12_apply, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine congrArg₂ (· + ·) ?_ ?_ <;>
      · rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hc; simp [hc.symm]
        · intro ha; exact (ha (Finset.mem_univ _)).elim
  · simp [hab]

/-- Multiplicativity of `QuantumGroup.UqGl2.embed13Mat`. -/
theorem embed13Mat_mul (K L : Matrix (Fin 2 × ι) (Fin 2 × ι) A) :
    embed13Mat (K * L) = embed13Mat K * embed13Mat L := by
  ext ⟨i₁, i₂, a⟩ ⟨j₁, j₂, b⟩
  simp only [embed13Mat_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i₂ <;> fin_cases j₂ <;> simp

/-- Multiplicativity of `QuantumGroup.UqGl2.embed23Mat`. -/
theorem embed23Mat_mul (K L : Matrix (Fin 2 × ι) (Fin 2 × ι) A) :
    embed23Mat (K * L) = embed23Mat K * embed23Mat L := by
  ext ⟨i₁, i₂, a⟩ ⟨j₁, j₂, b⟩
  simp only [embed23Mat_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i₁ <;> fin_cases j₁ <;> simp

/-- Multiplicativity of `QuantumGroup.UqGl2.embed13Pair`. -/
theorem embed13Pair_mul (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    embed13Pair (M * N) = embed13Pair M * embed13Pair N := embed13Mat_mul M N

/-- Multiplicativity of `QuantumGroup.UqGl2.embed23Pair`. -/
theorem embed23Pair_mul (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    embed23Pair (M * N) = embed23Pair M * embed23Pair N := embed23Mat_mul M N

end EmbedMul

section BlockMatrix

/-- Reindex a $2 \times 2$ matrix of $\iota \times \iota$ blocks as a matrix on `Fin 2 × ι`. -/
def blockMatrix {A ι : Type*} (K : Matrix (Fin 2) (Fin 2) (Matrix ι ι A)) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) A := Matrix.of fun p q ↦ K p.1 q.1 p.2 q.2

theorem blockMatrix_def {A ι : Type*} (K : Matrix (Fin 2) (Fin 2) (Matrix ι ι A)) :
    blockMatrix K = Matrix.of fun p q ↦ K p.1 q.1 p.2 q.2 := rfl

@[simp] theorem blockMatrix_apply {A ι : Type*} (K : Matrix (Fin 2) (Fin 2) (Matrix ι ι A))
    (p q : Fin 2 × ι) : blockMatrix K p q = K p.1 q.1 p.2 q.2 := rfl

@[simp] theorem blockMatrix_add {A ι : Type*} [Add A]
    (K L : Matrix (Fin 2) (Fin 2) (Matrix ι ι A)) :
    blockMatrix (K + L) = blockMatrix K + blockMatrix L := rfl

@[simp] theorem blockMatrix_smul {R A ι : Type*} [SMul R A] (c : R)
    (K : Matrix (Fin 2) (Fin 2) (Matrix ι ι A)) : blockMatrix (c • K) = c • blockMatrix K := rfl

/-- Functoriality of `QuantumGroup.UqGl2.blockMatrix` under arbitrary entrywise maps. -/
theorem blockMatrix_map {A B ι : Type*} (K : Matrix (Fin 2) (Fin 2) (Matrix ι ι A)) (f : A → B) :
    blockMatrix (K.map fun M ↦ M.map f) = (blockMatrix K).map f := rfl

@[simp] theorem blockMatrix_one {A ι : Type*} [Zero A] [One A] [DecidableEq ι] :
    blockMatrix (1 : Matrix (Fin 2) (Fin 2) (Matrix ι ι A)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h1 : i = j <;> by_cases h2 : a = b <;> simp [Matrix.one_apply, h1, h2]

/-- Multiplicativity of `QuantumGroup.UqGl2.blockMatrix`. -/
theorem blockMatrix_mul {A ι : Type*} [NonUnitalNonAssocSemiring A] [Fintype ι]
    (K L : Matrix (Fin 2) (Fin 2) (Matrix ι ι A)) :
    blockMatrix (K * L) = blockMatrix K * blockMatrix L := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- `QuantumGroup.UqGl2.blockMatrix` bundled as a `𝕜`-algebra isomorphism
`Matrix (Fin 2) (Fin 2) (Matrix ι ι A) ≃ₐ[𝕜] Matrix (Fin 2 × ι) (Fin 2 × ι) A`. -/
def blockMatrixEquiv (𝕜 : Type*) {ι A : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
    [Fintype ι] [DecidableEq ι] :
    Matrix (Fin 2) (Fin 2) (Matrix ι ι A) ≃ₐ[𝕜] Matrix (Fin 2 × ι) (Fin 2 × ι) A where
  toFun := blockMatrix
  invFun M := Matrix.of fun i j ↦ Matrix.of fun a b ↦ M (i, a) (j, b)
  left_inv K := by ext i j a b; rfl
  right_inv M := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
  map_mul' := blockMatrix_mul
  map_add' := blockMatrix_add
  map_smul' := blockMatrix_smul

@[simp] theorem blockMatrixEquiv_apply (𝕜 : Type*) {ι A : Type*} [CommSemiring 𝕜] [Semiring A]
    [Algebra 𝕜 A] [Fintype ι] [DecidableEq ι]
    (K : Matrix (Fin 2) (Fin 2) (Matrix ι ι A)) : blockMatrixEquiv 𝕜 K = blockMatrix K := rfl

@[simp] theorem blockMatrixEquiv_symm_apply (𝕜 : Type*) {ι A : Type*} [CommSemiring 𝕜]
    [Semiring A] [Algebra 𝕜 A] [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin 2 × ι) (Fin 2 × ι) A) (i j : Fin 2) (a b : ι) :
    (blockMatrixEquiv 𝕜).symm M i j a b = M (i, a) (j, b) := rfl

end BlockMatrix

end ThreeLegEmbeddings

/-! ### 4. Canonical XXZ $R$-matrices, Hecke / Temperley--Lieb algebra, and similarity -/

section CanonicalRMatrices

variable {𝕜 : Type*} [Field 𝕜]

/-- Standard upper-triangular $U_q(\mathfrak{gl}_2)$ $R$-matrix
$R = \mathrm{diag}(q, 1, 1, q) + (q - q^{-1}) E_{(0,1),(1,0)}$. -/
def rMatrix (q : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p r ↦
    if p = r then (if p.1 = p.2 then q else 1)
    else if p = (0, 1) ∧ r = (1, 0) then q - q⁻¹
    else 0

theorem rMatrix_def (q : 𝕜) :
    rMatrix q = Matrix.of fun p r ↦
      if p = r then (if p.1 = p.2 then q else 1)
      else if p = (0, 1) ∧ r = (1, 0) then q - q⁻¹
      else 0 := rfl

@[simp] theorem rMatrix_apply (q : 𝕜) (p r : Fin 2 × Fin 2) :
    rMatrix q p r =
      if p = r then (if p.1 = p.2 then q else 1)
      else if p = (0, 1) ∧ r = (1, 0) then q - q⁻¹
      else 0 := rfl

/-- Inverse $R$-matrix $R^{-1} = R|_{q \mapsto q^{-1}}$. -/
def rMatrixInv (q : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 := rMatrix q⁻¹

theorem rMatrixInv_def (q : 𝕜) : rMatrixInv q = rMatrix q⁻¹ := rfl

@[simp] theorem rMatrixInv_apply (q : 𝕜) (p r : Fin 2 × Fin 2) :
    rMatrixInv q p r = rMatrix q⁻¹ p r := rfl

/-- Leg-swapped $R$-matrix $R_{21} = P R P$. -/
def rMatrix21 (q : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 := swapLeg (rMatrix q)

theorem rMatrix21_def (q : 𝕜) : rMatrix21 q = swapLeg (rMatrix q) := rfl

@[simp] theorem rMatrix21_apply (q : 𝕜) (p r : Fin 2 × Fin 2) :
    rMatrix21 q p r = rMatrix q p.swap r.swap := rfl

/-- Temperley--Lieb / Hecke generator $U = P R - q I$. -/
def heckeU (q : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  permMatrix * rMatrix q - q • 1

theorem heckeU_def (q : 𝕜) : heckeU q = permMatrix * rMatrix q - q • 1 := rfl

@[simp] theorem heckeU_apply (q : 𝕜) (p r : Fin 2 × Fin 2) :
    heckeU q p r = rMatrix q p.swap r - q * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) p r :=
  by simp [heckeU, permMatrix_mul_apply]

/-- Right inverse relation $R R^{-1} = I$ when $q \ne 0$. -/
theorem rMatrix_mul_rMatrixInv (q : 𝕜) (hq : q ≠ 0) : rMatrix q * rMatrixInv q = 1 := by
  ext p r; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases p <;> fin_cases r <;> simp <;> field_simp

/-- Left inverse relation $R^{-1} R = I$ when $q \ne 0$. -/
theorem rMatrixInv_mul_rMatrix (q : 𝕜) (hq : q ≠ 0) : rMatrixInv q * rMatrix q = 1 := by
  ext p r; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases p <;> fin_cases r <;> simp <;> field_simp

/-- Hecke skein relation $R - P R^{-1} P = (q - q^{-1}) P$. -/
theorem rMatrix_sub_swap_inv (q : 𝕜) :
    rMatrix q - permMatrix * rMatrixInv q * permMatrix = (q - q⁻¹) • permMatrix := by
  ext p r; rw [Matrix.sub_apply, mul_permMatrix_apply, permMatrix_mul_apply, Matrix.smul_apply,
    smul_eq_mul]
  fin_cases p <;> fin_cases r <;> simp

private theorem embed12_mul_embed13Pair_apply {A : Type*} [Semiring A]
    (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) (p q : Fin 2 × Fin 2 × Fin 2) :
    (embed12 (ι := Fin 2) M * embed13Pair N) p q =
      ∑ k : Fin 2, M (p.1, p.2.1) (k, q.2.1) * N (k, p.2.2) (q.1, q.2.2) := by
  simp only [Matrix.mul_apply, embed12_apply, embed13Pair_apply, Fin.sum_univ_two,
    Fintype.sum_prod_type]; fin_cases p <;> fin_cases q <;> simp

private theorem embed23Pair_mul_embed13Pair_apply {A : Type*} [Semiring A]
    (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) (p q : Fin 2 × Fin 2 × Fin 2) :
    (embed23Pair M * embed13Pair N) p q =
      ∑ k : Fin 2, M p.2 (q.2.1, k) * N (p.1, k) (q.1, q.2.2) := by
  simp only [Matrix.mul_apply, embed23Pair_apply, embed13Pair_apply, Fin.sum_univ_two,
    Fintype.sum_prod_type]; fin_cases p <;> fin_cases q <;> simp

private theorem embed12_mul_embed23Pair_apply {A : Type*} [Semiring A]
    (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) (p q : Fin 2 × Fin 2 × Fin 2) :
    (embed12 (ι := Fin 2) M * embed23Pair N) p q =
      ∑ k : Fin 2, M (p.1, p.2.1) (q.1, k) * N (k, p.2.2) q.2 := by
  simp only [Matrix.mul_apply, embed12_apply, embed23Pair_apply, Fin.sum_univ_two,
    Fintype.sum_prod_type]; fin_cases p <;> fin_cases q <;> simp

private theorem sum_mul_embed12_apply {A : Type*} [Semiring A]
    (X : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) A)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) (p q : Fin 2 × Fin 2 × Fin 2) :
    (X * embed12 (ι := Fin 2) M) p q =
      ∑ r : Fin 2 × Fin 2, X p (r.1, r.2, q.2.2) * M (r.1, r.2) (q.1, q.2.1) := by
  simp only [Matrix.mul_apply, embed12_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
  fin_cases q <;> simp

private theorem ybe_entry_eq {A : Type*} [Semiring A]
    (M₁₂ M₁₃ M₂₃ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) (p q : Fin 2 × Fin 2 × Fin 2) :
    ((embed12 (ι := Fin 2) M₁₂ * embed13Pair M₁₃ * embed23Pair M₂₃) p q =
      (embed23Pair M₂₃ * embed13Pair M₁₃ * embed12 (ι := Fin 2) M₁₂) p q) ↔
    (∑ k : Fin 2, ∑ r : Fin 2 × Fin 2,
        M₁₂ (p.1, p.2.1) (k, r.1) * M₁₃ (k, p.2.2) (q.1, r.2) * M₂₃ r q.2 =
      ∑ r : Fin 2 × Fin 2, ∑ k : Fin 2,
        M₂₃ p.2 (r.2, k) * M₁₃ (p.1, k) (r.1, q.2.2) * M₁₂ (r.1, r.2) (q.1, q.2.1)) := by
  have hL : (embed12 (ι := Fin 2) M₁₂ * embed13Pair M₁₃ * embed23Pair M₂₃) p q =
      ∑ k : Fin 2, ∑ r : Fin 2 × Fin 2,
        M₁₂ (p.1, p.2.1) (k, r.1) * M₁₃ (k, p.2.2) (q.1, r.2) * M₂₃ r q.2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q.1]
    · simp_rw [embed12_mul_embed13Pair_apply, embed23Pair_apply]
      simp only [↓reduceIte, Finset.sum_mul]; exact Finset.sum_comm
    · intro a _ ha; exact Finset.sum_eq_zero fun r _ ↦ by simp [ha]
    · intro hq; exact (hq (Finset.mem_univ _)).elim
  have hR : (embed23Pair M₂₃ * embed13Pair M₁₃ * embed12 (ι := Fin 2) M₁₂) p q =
      ∑ r : Fin 2 × Fin 2, ∑ k : Fin 2,
        M₂₃ p.2 (r.2, k) * M₁₃ (p.1, k) (r.1, q.2.2) * M₁₂ (r.1, r.2) (q.1, q.2.1) := by
    rw [sum_mul_embed12_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [embed23Pair_mul_embed13Pair_apply, Finset.sum_mul]
  rw [hL, hR]

/-- Quantum Yang--Baxter equation $R_{12} R_{13} R_{23} = R_{23} R_{13} R_{12}$ for
`QuantumGroup.UqGl2.rMatrix`. -/
theorem rMatrix_ybe (q : 𝕜) :
    embed12 (rMatrix q) * embed13Pair (rMatrix q) * embed23Pair (rMatrix q) =
      embed23Pair (rMatrix q) * embed13Pair (rMatrix q) * embed12 (rMatrix q) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩; rw [ybe_entry_eq]
  simp only [Fin.sum_univ_two, Fintype.sum_prod_type]
  by_cases hq : q = 0
  · subst hq; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
      fin_cases f <;> simp
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
      fin_cases f <;> simp <;> field_simp <;> ring

/-- Quadratic Hecke / Temperley--Lieb relation $U^2 = -(q + q^{-1}) U$ when $q \ne 0$. -/
theorem heckeU_sq (q : 𝕜) (hq : q ≠ 0) :
    heckeU q * heckeU q = -(q + q⁻¹) • heckeU q := by
  ext p r; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases p <;> fin_cases r <;> simp <;> field_simp <;> ring

/-- Braid / Temperley--Lieb relation $U_{12} U_{23} U_{12} = U_{12}$ when $q \ne 0$. -/
theorem heckeU_braid (q : 𝕜) (hq : q ≠ 0) :
    embed12 (heckeU q) * embed23Pair (heckeU q) * embed12 (heckeU q) = embed12 (heckeU q) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩; rw [sum_mul_embed12_apply]
  have hL : (∑ r : Fin 2 × Fin 2,
        (embed12 (ι := Fin 2) (heckeU q) * embed23Pair (heckeU q)) (a, b, c) (r.1, r.2, f) *
          heckeU q r (d, e)) =
      ∑ r : Fin 2 × Fin 2, ∑ k : Fin 2,
        heckeU q (a, b) (r.1, k) * heckeU q (k, c) (r.2, f) * heckeU q r (d, e) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [embed12_mul_embed23Pair_apply, Finset.sum_mul]
  rw [hL]; simp only [embed12_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
    fin_cases f <;> simp <;> field_simp

/-- Spectral-parameter XXZ $R$-matrix $R(u)$ over `𝕜`. -/
def rMatrixSpectral (q u : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p r ↦
    if p = r then (if p.1 = p.2 then u * q - u⁻¹ * q⁻¹ else u - u⁻¹)
    else if p = r.swap then q - q⁻¹
    else 0

theorem rMatrixSpectral_def (q u : 𝕜) :
    rMatrixSpectral q u = Matrix.of fun p r ↦
      if p = r then (if p.1 = p.2 then u * q - u⁻¹ * q⁻¹ else u - u⁻¹)
      else if p = r.swap then q - q⁻¹
      else 0 := rfl

@[simp] theorem rMatrixSpectral_apply (q u : 𝕜) (p r : Fin 2 × Fin 2) :
    rMatrixSpectral q u p r =
      if p = r then (if p.1 = p.2 then u * q - u⁻¹ * q⁻¹ else u - u⁻¹)
      else if p = r.swap then q - q⁻¹
      else 0 := rfl

@[simp] theorem rMatrixSpectral_swapLeg (q u : 𝕜) :
    swapLeg (rMatrixSpectral q u) = rMatrixSpectral q u := by
  ext p r; fin_cases p <;> fin_cases r <;> simp

/-- Specialization $R(1) = (q - q^{-1}) P$. -/
theorem rMatrixSpectral_one (q : 𝕜) :
    rMatrixSpectral q 1 = (q - q⁻¹) • permMatrix := by
  ext p r; fin_cases p <;> fin_cases r <;> simp

/-- Spectral-parameter Yang--Baxter equation
$R_{12}(u/v) R_{13}(u) R_{23}(v) = R_{23}(v) R_{13}(u) R_{12}(u/v)$ when $q, u, v \ne 0$. -/
theorem rMatrixSpectral_ybe (q u v : 𝕜) (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    embed12 (rMatrixSpectral q (u / v)) * embed13Pair (rMatrixSpectral q u) *
        embed23Pair (rMatrixSpectral q v) =
      embed23Pair (rMatrixSpectral q v) * embed13Pair (rMatrixSpectral q u) *
        embed12 (rMatrixSpectral q (u / v)) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩; rw [ybe_entry_eq]
  simp only [Fin.sum_univ_two, Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
    fin_cases f <;> simp <;> field_simp <;> ring

/-- Non-symmetric spectral-parameter $R$-matrix $R^{ns}(u) = u R - u^{-1} R_{21}^{-1}$. -/
def rMatrixNonSymm (q u : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  u • rMatrix q - u⁻¹ • swapLeg (rMatrixInv q)

theorem rMatrixNonSymm_def (q u : 𝕜) :
    rMatrixNonSymm q u = u • rMatrix q - u⁻¹ • swapLeg (rMatrixInv q) := rfl

@[simp] theorem rMatrixNonSymm_apply (q u : 𝕜) (p r : Fin 2 × Fin 2) :
    rMatrixNonSymm q u p r = u * rMatrix q p r - u⁻¹ * rMatrix q⁻¹ p.swap r.swap := rfl

/-- Similarity matrix $\mathcal{M}(u) = \mathrm{diag}(u^{1/2}, u^{-1/2})$ for `uHalf^2 = u`. -/
def similMatrix (uHalf : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then uHalf else uHalf⁻¹) else 0

theorem similMatrix_def (uHalf : 𝕜) :
    similMatrix uHalf =
      Matrix.of fun i j ↦ if i = j then (if i = 0 then uHalf else uHalf⁻¹) else 0 := rfl

@[simp] theorem similMatrix_apply (uHalf : 𝕜) (i j : Fin 2) :
    similMatrix uHalf i j = if i = j then (if i = 0 then uHalf else uHalf⁻¹) else 0 := rfl

/-- Right inverse $\mathcal{M}(u) \mathcal{M}(u)^{-1} = I$ when $u^{1/2} \ne 0$. -/
theorem similMatrix_mul_inv (uHalf : 𝕜) (hu : uHalf ≠ 0) :
    similMatrix uHalf * similMatrix uHalf⁻¹ = 1 := by
  ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [hu]

/-- Left inverse $\mathcal{M}(u)^{-1} \mathcal{M}(u) = I$ when $u^{1/2} \ne 0$. -/
theorem similMatrix_inv_mul (uHalf : 𝕜) (hu : uHalf ≠ 0) :
    similMatrix uHalf⁻¹ * similMatrix uHalf = 1 := by
  ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [hu]

/-- Similarity relation
$R^{ns}(u/v) = \mathcal{M}(u)_1 \mathcal{M}(v)_2 R(u/v) \mathcal{M}(v)_2^{-1}
\mathcal{M}(u)_1^{-1}$ when `uHalf ^ 2 = u`, `vHalf ^ 2 = v`, and `uHalf, vHalf, q ≠ 0`. -/
theorem rMatrixNonSymm_eq_simil (q u v uHalf vHalf : 𝕜) (hq : q ≠ 0)
    (huHalf : uHalf ≠ 0) (hvHalf : vHalf ≠ 0) (hu : uHalf ^ 2 = u) (hv : vHalf ^ 2 = v) :
    rMatrixNonSymm q (u / v) =
      leg1 (similMatrix uHalf) * leg2 (similMatrix vHalf) * rMatrixSpectral q (u / v) *
        leg2 (similMatrix vHalf⁻¹) * leg1 (similMatrix uHalf⁻¹) := by
  subst hu hv
  have h1 : leg1 (similMatrix uHalf) * leg2 (similMatrix vHalf) =
      Matrix.diagonal fun p : Fin 2 × Fin 2 ↦
        (if p.1 = 0 then uHalf else uHalf⁻¹) * (if p.2 = 0 then vHalf else vHalf⁻¹) := by
    ext p r; rw [leg1_mul_leg2_apply, Matrix.diagonal_apply]; fin_cases p <;> fin_cases r <;> simp
  have h2 : leg2 (similMatrix vHalf⁻¹) * leg1 (similMatrix uHalf⁻¹) =
      Matrix.diagonal fun p : Fin 2 × Fin 2 ↦
        (if p.2 = 0 then vHalf⁻¹ else vHalf) * (if p.1 = 0 then uHalf⁻¹ else uHalf) := by
    ext p r; rw [leg2_mul_leg1_apply, Matrix.diagonal_apply]; fin_cases p <;> fin_cases r <;> simp
  rw [Matrix.mul_assoc _ (leg2 (similMatrix vHalf⁻¹)) (leg1 (similMatrix uHalf⁻¹)),
    Matrix.mul_assoc (leg1 (similMatrix uHalf) * leg2 (similMatrix vHalf))
      (rMatrixSpectral q (uHalf ^ 2 / vHalf ^ 2)), h1, h2]
  ext p r; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases p <;> fin_cases r <;> simp <;> field_simp; ring

end CanonicalRMatrices

/-! ### 5. RTT exchange relations and diagonal tensor conjugation -/

section RTTAndDiag

/-- Abstract RTT exchange relation $R L_1 L'_2 = L'_2 L_1 R$. -/
def IsRTTPair {A : Type*} [Semiring A] (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)
    (L L' : Matrix (Fin 2) (Fin 2) A) : Prop := R * leg1 L * leg2 L' = leg2 L' * leg1 L * R

@[simp] theorem isRTTPair_iff {A : Type*} [Semiring A]
    (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) (L L' : Matrix (Fin 2) (Fin 2) A) :
    IsRTTPair R L L' ↔ R * leg1 L * leg2 L' = leg2 L' * leg1 L * R := Iff.rfl

/-- Functoriality of `QuantumGroup.UqGl2.IsRTTPair` under ring homomorphisms. -/
theorem IsRTTPair.map {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    {R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A} {L L' : Matrix (Fin 2) (Fin 2) A}
    (h : IsRTTPair R L L') : IsRTTPair (f.mapMatrix R) (f.mapMatrix L) (f.mapMatrix L') := by
  have h1 : leg1 (f.mapMatrix L) = f.mapMatrix (leg1 L) := leg1_map L f (map_zero f)
  have h2 : leg2 (f.mapMatrix L') = f.mapMatrix (leg2 L') := leg2_map L' f (map_zero f)
  rw [isRTTPair_iff, h1, h2]; simpa only [← f.mapMatrix.map_mul] using congrArg f.mapMatrix h

private theorem includeLeft_mapMatrix_algebraMap {𝕜 A B : Type*} [CommSemiring 𝕜]
    [Semiring A] [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    (Algebra.TensorProduct.includeLeft : A →ₐ[𝕜] A ⊗[𝕜] B).toRingHom.mapMatrix
        ((algebraMap 𝕜 A).mapMatrix M) =
      (algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix M := by
  ext p q; exact (Algebra.TensorProduct.includeLeft : A →ₐ[𝕜] A ⊗[𝕜] B).commutes (M p q)

private theorem includeRight_mapMatrix_algebraMap {𝕜 A B : Type*} [CommSemiring 𝕜]
    [Semiring A] [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B).toRingHom.mapMatrix
        ((algebraMap 𝕜 B).mapMatrix M) =
      (algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix M := by
  ext p q; exact (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B).commutes (M p q)

private theorem isRTTPair_tensorLeft {𝕜 A B : Type*} [CommSemiring 𝕜]
    [Semiring A] [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B]
    {R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} {L L' : Matrix (Fin 2) (Fin 2) A}
    (hL : IsRTTPair ((algebraMap 𝕜 A).mapMatrix R) L L') :
    IsRTTPair ((algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R) (tensorLeft L) (tensorLeft L') := by
  have h := hL.map (Algebra.TensorProduct.includeLeft : A →ₐ[𝕜] A ⊗[𝕜] B).toRingHom
  rw [includeLeft_mapMatrix_algebraMap] at h; exact h

private theorem isRTTPair_tensorRight {𝕜 A B : Type*} [CommSemiring 𝕜]
    [Semiring A] [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B]
    {R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} {L L' : Matrix (Fin 2) (Fin 2) B}
    (hL : IsRTTPair ((algebraMap 𝕜 B).mapMatrix R) L L') :
    IsRTTPair ((algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R) (tensorRight L) (tensorRight L') := by
  have h := hL.map (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B).toRingHom
  rw [includeRight_mapMatrix_algebraMap] at h; exact h


/-- Tensor product of two RTT pairs via `QuantumGroup.UqGl2.matMulTensor12`. -/
theorem IsRTTPair.tensor_mul {𝕜 A B : Type*} [CommSemiring 𝕜]
    [Semiring A] [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B]
    {R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜}
    {L L' : Matrix (Fin 2) (Fin 2) A} {M M' : Matrix (Fin 2) (Fin 2) B}
    (hL : IsRTTPair ((algebraMap 𝕜 A).mapMatrix R) L L')
    (hM : IsRTTPair ((algebraMap 𝕜 B).mapMatrix R) M M') :
    IsRTTPair ((algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R)
      (matMulTensor12 L M) (matMulTensor12 L' M') := by
  have hLA := isRTTPair_tensorLeft (B := B) hL
  have hMB := isRTTPair_tensorRight (A := A) hM
  rw [isRTTPair_iff] at hLA hMB ⊢
  rw [Matrix.mul_assoc ((algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R),
    leg1_matMulTensor12_mul_leg2 (𝕜 := 𝕜), matMulTensor12_eq_tensorLeft_mul_tensorRight,
    matMulTensor12_eq_tensorLeft_mul_tensorRight, leg1_mul, leg2_mul]
  calc _ = leg2 (tensorLeft L' : Matrix _ _ (A ⊗[𝕜] B)) *
        leg1 (tensorLeft L : Matrix _ _ (A ⊗[𝕜] B)) *
        ((algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R *
          leg1 (tensorRight M : Matrix _ _ (A ⊗[𝕜] B)) *
          leg2 (tensorRight M' : Matrix _ _ (A ⊗[𝕜] B))) := by
        simp only [← Matrix.mul_assoc]; rw [hLA]
    _ = leg2 (tensorLeft L' : Matrix _ _ (A ⊗[𝕜] B)) *
        (leg1 (tensorLeft L : Matrix _ _ (A ⊗[𝕜] B)) *
          leg2 (tensorRight M' : Matrix _ _ (A ⊗[𝕜] B))) *
        leg1 (tensorRight M : Matrix _ _ (A ⊗[𝕜] B)) *
        (algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R := by rw [hMB]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [leg1_tensorLeft_comm_leg2_tensorRight]; simp only [Matrix.mul_assoc]


private theorem leg1_diagonal_mul_leg2_diagonal_comm_of_swapSupport {𝕜 : Type*} [CommSemiring 𝕜]
    (d : Fin 2 → 𝕜) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
    (hM : ∀ p r, M p r ≠ 0 → p = r ∨ p = r.swap) :
    leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d) * M =
      M * (leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d)) := by
  ext p r
  have hD : leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d) =
      Matrix.diagonal fun x : Fin 2 × Fin 2 ↦ d x.1 * d x.2 := by
    ext x y; rw [leg1_mul_leg2_apply, Matrix.diagonal_apply]; fin_cases x <;> fin_cases y <;> simp
  rw [hD, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hzero : M p r = 0
  · simp [hzero]
  · rcases hM p r hzero with hpr | hswap
    · subst hpr; exact mul_comm _ _
    · subst hswap; simp [mul_comm]

/-- Diagonal tensor conjugation commutes with `QuantumGroup.UqGl2.rMatrix`. -/
theorem leg1_diagonal_mul_leg2_diagonal_comm_rMatrix {𝕜 : Type*} [Field 𝕜]
    (d : Fin 2 → 𝕜) (q : 𝕜) :
    leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d) * rMatrix q =
      rMatrix q * (leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d)) := by
  refine leg1_diagonal_mul_leg2_diagonal_comm_of_swapSupport d (rMatrix q) fun p r hne ↦ ?_
  by_cases hpr : p = r; · exact Or.inl hpr
  by_cases hp01 : p = (0, 1) ∧ r = (1, 0)
  · exact Or.inr (by rw [hp01.1, hp01.2]; rfl)
  · exact False.elim (hne (by simp [rMatrix_apply, hpr, hp01]))


/-- Diagonal tensor conjugation commutes with `QuantumGroup.UqGl2.rMatrixSpectral`. -/
theorem leg1_diagonal_mul_leg2_diagonal_comm_rMatrixSpectral {𝕜 : Type*} [Field 𝕜]
    (d : Fin 2 → 𝕜) (q u : 𝕜) :
    leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d) * rMatrixSpectral q u =
      rMatrixSpectral q u * (leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d)) := by
  refine leg1_diagonal_mul_leg2_diagonal_comm_of_swapSupport d (rMatrixSpectral q u)
    fun p r hne ↦ ?_
  by_cases hpr : p = r; · exact Or.inl hpr
  by_cases hswap : p = r.swap; · exact Or.inr hswap
  exact False.elim (hne (by simp [rMatrixSpectral_apply, hpr, hswap]))


end RTTAndDiag

end UqGl2

end QuantumGroup
