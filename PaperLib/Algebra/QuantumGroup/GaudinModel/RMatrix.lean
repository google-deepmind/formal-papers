/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Skrypnyk--Links Non-Skew-Symmetric Classical $r$-Matrix and Boundary Matrix

This module defines the $4 \times 4$ rational/hyperbolic Skrypnyk--Links non-skew-symmetric
classical $r$-matrix on $\mathbb{C}^2 \otimes \mathbb{C}^2$, proves its Pauli--permutation
representation and modified classical Yang--Baxter equation (CYBE), and establishes the linear
$r$-matrix commutator compatibility for the $2 \times 2$ boundary matrix $\mathcal{J}(u)$:

1. `GaudinModel.pauliZ`, `GaudinModel.pauliX`, `GaudinModel.permMat`, `GaudinModel.swapLeg`:
   Pauli matrices, tensor-factor permutation matrix $P$, and tensor-factor swap
   $M \mapsto M^{(21)}$.
2. `GaudinModel.skrypnykRMatrix`, `GaudinModel.skrypnykRMatrix_eq_pauli_perm`: the $4 \times 4$
   Skrypnyk--Links $r$-matrix
   $r(u, v) = ((u / (u - v))(I \otimes I) + (u / (u + v))(\sigma^z \otimes \sigma^z)) P$.
3. `GaudinModel.embed12`, `GaudinModel.embed21`, `GaudinModel.embed13`, `GaudinModel.embed23`,
   `GaudinModel.skrypnykRMatrix_cybe`: three-fold tensor leg embeddings on
   $(\mathbb{C}^2)^{\otimes 3}$ and the modified classical Yang--Baxter equation
   $[r_{12}(u,v), r_{23}(v,w)] - [r_{21}(v,u), r_{13}(u,w)] + [r_{13}(u,w), r_{23}(v,w)] = 0$.
4. `GaudinModel.leg1`, `GaudinModel.leg2`, `GaudinModel.boundaryMat`,
   `GaudinModel.boundaryMat_comm_rMatrix`: left/right leg embeddings, boundary matrix
   $\mathcal{J}(u)$, and linear compatibility
   $[\mathcal{J}_2(v), r_{12}(u,v)] - [\mathcal{J}_1(u), r_{21}(v,u)] = 0$.

## References

* Jon Links, *The Yang-Baxter paradox*, arXiv:2105.02437 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Kronecker Matrix

namespace GaudinModel

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem fin2_prod2_sum {M : Type*} [AddCommMonoid M] (f : Fin 2 × Fin 2 → M) :
    ∑ r : Fin 2 × Fin 2, f r = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]; ac_rfl

private theorem fin2_prod3_sum {M : Type*} [AddCommMonoid M]
    (f : Fin 2 × Fin 2 × Fin 2 → M) :
    ∑ r : Fin 2 × Fin 2 × Fin 2, f r =
      f (0, 0, 0) + f (0, 0, 1) + f (0, 1, 0) + f (0, 1, 1) +
      f (1, 0, 0) + f (1, 0, 1) + f (1, 1, 0) + f (1, 1, 1) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]; ac_rfl

/-! ### 1. Skrypnyk--Links classical $r$-matrix, modified CYBE, and boundary matrix -/

section RMatrix

/-- The Pauli matrix $\sigma^z = \mathrm{diag}(1, -1)$ on $\mathbb{C}^2$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => -1
    | _, _ => 0

/-- Definitional equality for `GaudinModel.pauliZ`. -/
theorem pauliZ_def :
    pauliZ = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => 1
      | 1, 1 => -1
      | _, _ => 0 := by rfl

@[simp] theorem pauliZ_zero_zero : pauliZ 0 0 = 1 := by rfl

@[simp] theorem pauliZ_zero_one : pauliZ 0 1 = 0 := by rfl

@[simp] theorem pauliZ_one_zero : pauliZ 1 0 = 0 := by rfl

@[simp] theorem pauliZ_one_one : pauliZ 1 1 = -1 := by rfl

/-- The Pauli matrix $\sigma^x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ on $\mathbb{C}^2$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => 0

/-- Definitional equality for `GaudinModel.pauliX`. -/
theorem pauliX_def :
    pauliX = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 1 => 1
      | 1, 0 => 1
      | _, _ => 0 := by rfl

@[simp] theorem pauliX_zero_zero : pauliX 0 0 = 0 := by rfl

@[simp] theorem pauliX_zero_one : pauliX 0 1 = 1 := by rfl

@[simp] theorem pauliX_one_zero : pauliX 1 0 = 1 := by rfl

@[simp] theorem pauliX_one_one : pauliX 1 1 = 0 := by rfl

/-- Tensor-factor permutation matrix $P$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$ with entries
$P_{(i,j),(k,l)} = \delta_{i,l}\delta_{j,k}$. -/
noncomputable def permMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p = q.swap then 1 else 0

/-- Definitional equality for `GaudinModel.permMat`. -/
theorem permMat_def : permMat = Matrix.of fun p q ↦ if p = q.swap then 1 else 0 := by rfl

@[simp, grind =]
theorem permMat_apply (p q : Fin 2 × Fin 2) :
    permMat p q = if p = q.swap then 1 else 0 := by rfl

/-- Right multiplication by `permMat` swaps the column tensor indices. -/
@[simp, grind =]
theorem mul_permMat_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (p q : Fin 2 × Fin 2) :
    (M * permMat) p q = M p q.swap := by
  rw [Matrix.mul_apply, fin2_prod2_sum]; rcases q with ⟨q1, q2⟩
  rcases fin2_cases q1 with rfl | rfl <;> rcases fin2_cases q2 with rfl | rfl <;>
    simp [permMat_apply]

/-- Tensor-factor swap $M \mapsto M^{(21)}$ on operators on $R^2 \otimes R^2$. -/
def swapLeg {R : Type*} (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R := Matrix.of fun p q ↦ M p.swap q.swap

/-- Definitional equality for `GaudinModel.swapLeg`. -/
theorem swapLeg_def {R : Type*} (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    swapLeg M = Matrix.of fun p q ↦ M p.swap q.swap := by rfl

@[simp, grind =] theorem swapLeg_apply {R : Type*} (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
    (p q : Fin 2 × Fin 2) : swapLeg M p q = M p.swap q.swap := by rfl

@[simp, grind =] theorem swapLeg_swapLeg {R : Type*}
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    swapLeg (swapLeg M) = M := by ext p q; simp [swapLeg_apply]

/-- The Skrypnyk--Links rational/hyperbolic non-skew-symmetric classical $r$-matrix
$r(u, v) = ((u / (u - v))(I \otimes I) + (u / (u + v))(\sigma^z \otimes \sigma^z)) P$. -/
noncomputable def skrypnykRMatrix (u v : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    if p = q.swap then
      if p.1 = p.2 then 2 * u ^ 2 / (u ^ 2 - v ^ 2) else 2 * u * v / (u ^ 2 - v ^ 2)
    else 0

/-- Definitional equality for `GaudinModel.skrypnykRMatrix`. -/
theorem skrypnykRMatrix_def (u v : ℂ) :
    skrypnykRMatrix u v =
      Matrix.of fun p q ↦
        if p = q.swap then
          if p.1 = p.2 then 2 * u ^ 2 / (u ^ 2 - v ^ 2) else 2 * u * v / (u ^ 2 - v ^ 2)
        else 0 := by rfl

@[simp, grind =] theorem skrypnykRMatrix_apply (u v : ℂ) (p q : Fin 2 × Fin 2) :
    skrypnykRMatrix u v p q =
      if p = q.swap then
        if p.1 = p.2 then 2 * u ^ 2 / (u ^ 2 - v ^ 2) else 2 * u * v / (u ^ 2 - v ^ 2)
      else 0 := by rfl

/-- Top-left diagonal entry $r(u, v)_{(0,0),(0,0)} = 2u^2 / (u^2 - v^2)$. -/
theorem skrypnykRMatrix_zero_zero (u v : ℂ) :
    skrypnykRMatrix u v (0, 0) (0, 0) = 2 * u ^ 2 / (u ^ 2 - v ^ 2) := by simp

/-- Bottom-right diagonal entry $r(u, v)_{(1,1),(1,1)} = 2u^2 / (u^2 - v^2)$. -/
theorem skrypnykRMatrix_one_one (u v : ℂ) :
    skrypnykRMatrix u v (1, 1) (1, 1) = 2 * u ^ 2 / (u ^ 2 - v ^ 2) := by simp

/-- Off-diagonal entry $r(u, v)_{(0,1),(1,0)} = 2uv / (u^2 - v^2)$. -/
theorem skrypnykRMatrix_zero_one_one_zero (u v : ℂ) :
    skrypnykRMatrix u v (0, 1) (1, 0) = 2 * u * v / (u ^ 2 - v ^ 2) := by simp

/-- Off-diagonal entry $r(u, v)_{(1,0),(0,1)} = 2uv / (u^2 - v^2)$. -/
theorem skrypnykRMatrix_one_zero_zero_one (u v : ℂ) :
    skrypnykRMatrix u v (1, 0) (0, 1) = 2 * u * v / (u ^ 2 - v ^ 2) := by simp

/-- Off the permutation support `p = q.swap`, the Skrypnyk--Links $r$-matrix vanishes. -/
theorem skrypnykRMatrix_eq_zero_of_ne_swap {u v : ℂ} {p q : Fin 2 × Fin 2} (h : p ≠ q.swap) :
    skrypnykRMatrix u v p q = 0 := by simp [skrypnykRMatrix_apply, h]

/-- Symmetry $r_{21}(u, v) = r_{12}(u, v)$ of the Skrypnyk--Links $r$-matrix under tensor swap. -/
@[simp] theorem swapLeg_skrypnykRMatrix (u v : ℂ) :
    swapLeg (skrypnykRMatrix u v) = skrypnykRMatrix u v := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
    simp [swapLeg_apply, skrypnykRMatrix_apply]

/-- Pauli--permutation representation of the Skrypnyk--Links classical $r$-matrix whenever
$u^2 \neq v^2$. -/
theorem skrypnykRMatrix_eq_pauli_perm {u v : ℂ} (huv : u ^ 2 ≠ v ^ 2) :
    skrypnykRMatrix u v =
      ((u / (u - v)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1) +
        (u / (u + v)) • (pauliZ ⊗ₖ pauliZ)) * permMat := by
  have hsub : u - v ≠ 0 := fun h ↦ huv (by rw [sub_eq_zero.mp h])
  have hadd : u + v ≠ 0 := fun h ↦ huv (by rw [eq_neg_of_add_eq_zero_left h, neg_sq])
  have hdiff : u ^ 2 - v ^ 2 ≠ 0 := sub_ne_zero.mpr huv
  ext ⟨i, j⟩ ⟨k, l⟩; rw [mul_permMat_apply]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
    simp only [skrypnykRMatrix_apply, Prod.swap_prod_mk, Matrix.add_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, pauliZ_zero_zero, pauliZ_zero_one,
      pauliZ_one_zero, pauliZ_one_one, smul_eq_mul, Fin.isValue, zero_ne_one, one_ne_zero,
      Prod.mk.injEq, and_true, and_false, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] <;>
    (field_simp [hsub, hadd, hdiff]; ring)

/-- Embedding $M \mapsto M^{(12)} = M \otimes I_2$ into factors $(1, 2)$ of
$\mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
def embed12 (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0

/-- Embedding $M \mapsto M^{(21)}$ into factors $(2, 1)$ of
$\mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
def embed21 (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.2.1, p.1) (q.2.1, q.1) else 0

/-- Embedding $M \mapsto M^{(13)}$ into factors $(1, 3)$ of
$\mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
def embed13 (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.2.1 = q.2.1 then M (p.1, p.2.2) (q.1, q.2.2) else 0

/-- Embedding $M \mapsto M^{(23)} = I_2 \otimes M$ into factors $(2, 3)$ of
$\mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
def embed23 (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M (p.2.1, p.2.2) (q.2.1, q.2.2) else 0

/-- Definitional equality for `GaudinModel.embed12`. -/
theorem embed12_def (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embed12 M =
      Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0 := by rfl

/-- Definitional equality for `GaudinModel.embed21`. -/
theorem embed21_def (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embed21 M =
      Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.2.1, p.1) (q.2.1, q.1) else 0 := by rfl

/-- Definitional equality for `GaudinModel.embed13`. -/
theorem embed13_def (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embed13 M =
      Matrix.of fun p q ↦ if p.2.1 = q.2.1 then M (p.1, p.2.2) (q.1, q.2.2) else 0 := by rfl

/-- Definitional equality for `GaudinModel.embed23`. -/
theorem embed23_def (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embed23 M =
      Matrix.of fun p q ↦ if p.1 = q.1 then M (p.2.1, p.2.2) (q.2.1, q.2.2) else 0 := by rfl

@[simp, grind =] theorem embed12_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin 2 × Fin 2 × Fin 2) :
    embed12 M p q = if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0 := by rfl

@[simp, grind =] theorem embed21_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin 2 × Fin 2 × Fin 2) :
    embed21 M p q = if p.2.2 = q.2.2 then M (p.2.1, p.1) (q.2.1, q.1) else 0 := by rfl

@[simp, grind =] theorem embed13_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin 2 × Fin 2 × Fin 2) :
    embed13 M p q = if p.2.1 = q.2.1 then M (p.1, p.2.2) (q.1, q.2.2) else 0 := by rfl

@[simp, grind =] theorem embed23_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin 2 × Fin 2 × Fin 2) :
    embed23 M p q = if p.1 = q.1 then M (p.2.1, p.2.2) (q.2.1, q.2.2) else 0 := by rfl

/-- `embed21 M` equals `embed12 (swapLeg M)`. -/
theorem embed21_eq_embed12_swapLeg (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embed21 M = embed12 (swapLeg M) := by rfl

private theorem embed12_mul_embed23_apply (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin 2 × Fin 2 × Fin 2) : (embed12 M * embed23 N) p q =
      M (p.1, p.2.1) (q.1, 0) * N (0, p.2.2) (q.2.1, q.2.2) +
        M (p.1, p.2.1) (q.1, 1) * N (1, p.2.2) (q.2.1, q.2.2) := by
  rw [Matrix.mul_apply, fin2_prod3_sum]
  rcases fin2_cases p.2.2 with hp | hp <;> rcases fin2_cases q.1 with hq | hq <;>
    simp [hp, hq, embed12_apply, embed23_apply]

private theorem embed23_mul_embed12_apply (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin 2 × Fin 2 × Fin 2) : (embed23 N * embed12 M) p q =
      N (p.2.1, p.2.2) (0, q.2.2) * M (p.1, 0) (q.1, q.2.1) +
        N (p.2.1, p.2.2) (1, q.2.2) * M (p.1, 1) (q.1, q.2.1) := by
  rw [Matrix.mul_apply, fin2_prod3_sum]
  rcases fin2_cases p.1 with hp | hp <;> rcases fin2_cases q.2.2 with hq | hq <;>
    simp [hp, hq, embed12_apply, embed23_apply]

private theorem embed12_mul_embed13_apply (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin 2 × Fin 2 × Fin 2) : (embed12 M * embed13 N) p q =
      M (p.1, p.2.1) (0, q.2.1) * N (0, p.2.2) (q.1, q.2.2) +
        M (p.1, p.2.1) (1, q.2.1) * N (1, p.2.2) (q.1, q.2.2) := by
  rw [Matrix.mul_apply, fin2_prod3_sum]
  rcases fin2_cases p.2.2 with hp | hp <;> rcases fin2_cases q.2.1 with hq | hq <;>
    simp [hp, hq, embed12_apply, embed13_apply]

private theorem embed13_mul_embed12_apply (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin 2 × Fin 2 × Fin 2) : (embed13 N * embed12 M) p q =
      N (p.1, p.2.2) (0, q.2.2) * M (0, p.2.1) (q.1, q.2.1) +
        N (p.1, p.2.2) (1, q.2.2) * M (1, p.2.1) (q.1, q.2.1) := by
  rw [Matrix.mul_apply, fin2_prod3_sum]
  rcases fin2_cases p.2.1 with hp | hp <;> rcases fin2_cases q.2.2 with hq | hq <;>
    simp [hp, hq, embed12_apply, embed13_apply]

private theorem embed13_mul_embed23_apply (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin 2 × Fin 2 × Fin 2) : (embed13 M * embed23 N) p q =
      M (p.1, p.2.2) (q.1, 0) * N (p.2.1, 0) (q.2.1, q.2.2) +
        M (p.1, p.2.2) (q.1, 1) * N (p.2.1, 1) (q.2.1, q.2.2) := by
  rw [Matrix.mul_apply, fin2_prod3_sum]
  rcases fin2_cases p.2.1 with hp | hp <;> rcases fin2_cases q.1 with hq | hq <;>
    simp [hp, hq, embed13_apply, embed23_apply]

private theorem embed23_mul_embed13_apply (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin 2 × Fin 2 × Fin 2) : (embed23 N * embed13 M) p q =
      N (p.2.1, p.2.2) (q.2.1, 0) * M (p.1, 0) (q.1, q.2.2) +
        N (p.2.1, p.2.2) (q.2.1, 1) * M (p.1, 1) (q.1, q.2.2) := by
  rw [Matrix.mul_apply, fin2_prod3_sum]
  rcases fin2_cases p.1 with hp | hp <;> rcases fin2_cases q.2.1 with hq | hq <;>
    simp [hp, hq, embed13_apply, embed23_apply]

/-- **Modified classical Yang--Baxter equation** for the non-skew-symmetric Skrypnyk--Links
$r$-matrix:
$[r_{12}(u,v), r_{23}(v,w)] - [r_{21}(v,u), r_{13}(u,w)] + [r_{13}(u,w), r_{23}(v,w)] = 0$
for all $u, v, w \in \mathbb{C}$ with $u^2 \neq v^2$, $v^2 \neq w^2$, and $u^2 \neq w^2$. -/
theorem skrypnykRMatrix_cybe {u v w : ℂ}
    (huv : u ^ 2 ≠ v ^ 2) (hvw : v ^ 2 ≠ w ^ 2) (huw : u ^ 2 ≠ w ^ 2) :
    (embed12 (skrypnykRMatrix u v) * embed23 (skrypnykRMatrix v w) -
      embed23 (skrypnykRMatrix v w) * embed12 (skrypnykRMatrix u v)) -
    (embed21 (skrypnykRMatrix v u) * embed13 (skrypnykRMatrix u w) -
      embed13 (skrypnykRMatrix u w) * embed21 (skrypnykRMatrix v u)) +
    (embed13 (skrypnykRMatrix u w) * embed23 (skrypnykRMatrix v w) -
      embed23 (skrypnykRMatrix v w) * embed13 (skrypnykRMatrix u w)) = 0 := by
  have huv' : u ^ 2 - v ^ 2 ≠ 0 := sub_ne_zero.mpr huv
  have hvw' : v ^ 2 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hvw
  have huw' : u ^ 2 - w ^ 2 ≠ 0 := sub_ne_zero.mpr huw
  have hv_eq : v ^ 2 - u ^ 2 = -(u ^ 2 - v ^ 2) := by ring
  rw [embed21_eq_embed12_swapLeg, swapLeg_skrypnykRMatrix]; ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
    embed12_mul_embed23_apply, embed23_mul_embed12_apply, embed12_mul_embed13_apply,
    embed13_mul_embed12_apply, embed13_mul_embed23_apply, embed23_mul_embed13_apply]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases i' with rfl | rfl <;>
    rcases fin2_cases j' with rfl | rfl <;> rcases fin2_cases k' with rfl | rfl <;>
    simp only [skrypnykRMatrix_apply, Prod.swap_prod_mk, Prod.mk.injEq, Fin.isValue,
      zero_ne_one, one_ne_zero, and_true, and_false, ↓reduceIte, hv_eq, div_neg,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;>
    (field_simp [huv', hvw', huw']; ring)

/-- Left tensor-factor embedding $A \mapsto A \otimes I_2$ on $R^2 \otimes R^2$. -/
def leg1 {R : Type*} [Zero R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun p q ↦ if p.2 = q.2 then A p.1 q.1 else 0

/-- Right tensor-factor embedding $B \mapsto I_2 \otimes B$ on $R^2 \otimes R^2$. -/
def leg2 {R : Type*} [Zero R] (B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then B p.2 q.2 else 0

/-- Definitional equality for `GaudinModel.leg1`. -/
theorem leg1_def {R : Type*} [Zero R] (A : Matrix (Fin 2) (Fin 2) R) :
    leg1 A = Matrix.of fun p q ↦ if p.2 = q.2 then A p.1 q.1 else 0 := by rfl

/-- Definitional equality for `GaudinModel.leg2`. -/
theorem leg2_def {R : Type*} [Zero R] (B : Matrix (Fin 2) (Fin 2) R) :
    leg2 B = Matrix.of fun p q ↦ if p.1 = q.1 then B p.2 q.2 else 0 := by rfl

@[simp, grind =] theorem leg1_apply {R : Type*} [Zero R] (A : Matrix (Fin 2) (Fin 2) R)
    (p q : Fin 2 × Fin 2) : leg1 A p q = if p.2 = q.2 then A p.1 q.1 else 0 := by rfl

@[simp, grind =] theorem leg2_apply {R : Type*} [Zero R] (B : Matrix (Fin 2) (Fin 2) R)
    (p q : Fin 2 × Fin 2) : leg2 B p q = if p.1 = q.1 then B p.2 q.2 else 0 := by rfl

/-- The $2 \times 2$ boundary matrix $\mathcal{J}(u)$ with entries
$(\alpha, u\beta; u\beta, -\alpha)$. -/
def boundaryMat (α β u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => α
    | 0, 1 => u * β
    | 1, 0 => u * β
    | _, _ => -α

/-- Definitional equality for `GaudinModel.boundaryMat`. -/
theorem boundaryMat_def (α β u : ℂ) :
    boundaryMat α β u = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => α
      | 0, 1 => u * β
      | 1, 0 => u * β
      | _, _ => -α := by rfl

@[simp] theorem boundaryMat_zero_zero (α β u : ℂ) : boundaryMat α β u 0 0 = α := by rfl

@[simp] theorem boundaryMat_zero_one (α β u : ℂ) : boundaryMat α β u 0 1 = u * β := by rfl

@[simp] theorem boundaryMat_one_zero (α β u : ℂ) : boundaryMat α β u 1 0 = u * β := by rfl

@[simp] theorem boundaryMat_one_one (α β u : ℂ) : boundaryMat α β u 1 1 = -α := by rfl

/-- Entrywise formula for left multiplication by `leg2 B`. -/
theorem leg2_mul_apply {R : Type*} [NonUnitalNonAssocSemiring R]
    (B : Matrix (Fin 2) (Fin 2) R) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
    (p q : Fin 2 × Fin 2) : (leg2 B * M) p q = B p.2 0 * M (p.1, 0) q + B p.2 1 * M (p.1, 1) q := by
  rw [Matrix.mul_apply, fin2_prod2_sum]; rcases fin2_cases p.1 with h | h <;> simp [h, leg2_apply]

/-- Entrywise formula for right multiplication by `leg2 B`. -/
theorem mul_leg2_apply {R : Type*} [NonUnitalNonAssocSemiring R]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (B : Matrix (Fin 2) (Fin 2) R)
    (p q : Fin 2 × Fin 2) : (M * leg2 B) p q = M p (q.1, 0) * B 0 q.2 + M p (q.1, 1) * B 1 q.2 := by
  rw [Matrix.mul_apply, fin2_prod2_sum]; rcases fin2_cases q.1 with h | h <;> simp [h, leg2_apply]

/-- Entrywise formula for left multiplication by `leg1 A`. -/
theorem leg1_mul_apply {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin 2) (Fin 2) R) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
    (p q : Fin 2 × Fin 2) : (leg1 A * M) p q = A p.1 0 * M (0, p.2) q + A p.1 1 * M (1, p.2) q := by
  rw [Matrix.mul_apply, fin2_prod2_sum]; rcases fin2_cases p.2 with h | h <;> simp [h, leg1_apply]

/-- Entrywise formula for right multiplication by `leg1 A`. -/
theorem mul_leg1_apply {R : Type*} [NonUnitalNonAssocSemiring R]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (A : Matrix (Fin 2) (Fin 2) R)
    (p q : Fin 2 × Fin 2) : (M * leg1 A) p q = M p (0, q.2) * A 0 q.1 + M p (1, q.2) * A 1 q.1 := by
  rw [Matrix.mul_apply, fin2_prod2_sum]; rcases fin2_cases q.2 with h | h <;> simp [h, leg1_apply]

/-- Linear compatibility of the boundary matrix $\mathcal{J}(u)$ with the Skrypnyk--Links
$r$-matrix: $[\mathcal{J}_2(v), r_{12}(u,v)] - [\mathcal{J}_1(u), r_{21}(v,u)] = 0$
whenever $u^2 \neq v^2$. -/
theorem boundaryMat_comm_rMatrix (α β : ℂ) {u v : ℂ} (huv : u ^ 2 ≠ v ^ 2) :
    (leg2 (boundaryMat α β v) * skrypnykRMatrix u v -
      skrypnykRMatrix u v * leg2 (boundaryMat α β v)) -
    (leg1 (boundaryMat α β u) * swapLeg (skrypnykRMatrix v u) -
      swapLeg (skrypnykRMatrix v u) * leg1 (boundaryMat α β u)) = 0 := by
  have huv' : u ^ 2 - v ^ 2 ≠ 0 := sub_ne_zero.mpr huv
  have hv_eq : v ^ 2 - u ^ 2 = -(u ^ 2 - v ^ 2) := by ring
  rw [swapLeg_skrypnykRMatrix]; ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sub_apply, Matrix.zero_apply,
    leg2_mul_apply, mul_leg2_apply, leg1_mul_apply, mul_leg1_apply]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl <;>
    simp only [boundaryMat_zero_zero, boundaryMat_zero_one, boundaryMat_one_zero,
      boundaryMat_one_one, skrypnykRMatrix_apply, Prod.swap_prod_mk, Prod.mk.injEq, Fin.isValue,
      zero_ne_one, one_ne_zero, and_true, and_false, ↓reduceIte, hv_eq, div_neg,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] <;>
    (field_simp [huv']; ring)

end RMatrix

end GaudinModel
