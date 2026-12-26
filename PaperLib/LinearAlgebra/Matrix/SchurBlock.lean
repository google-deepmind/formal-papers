/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Schur Complements, Woodbury Identities, and Block Congruences

This module establishes positive-definiteness preservation under full-column-rank congruence,
Schur complements and explicit `2 × 2` block inverses for positive-definite real block matrices,
the Woodbury matrix identity, and `Fin 2 × ι` Kronecker-block congruence identities. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Matrix.finTwoProdEquivSum`: equivalence `Fin 2 × ι ≃ ι ⊕ ι` splitting a `2 × 2` block index
  into upper (`0`) and lower (`1`) summands.
* `Matrix.reindexFinTwoBlock`: reindexing of a `(Fin 2 × ι) × (Fin 2 × ι)` matrix into
  `(ι ⊕ ι) × (ι ⊕ ι)` block form.

## Main results

* `Matrix.PosDef.mul_transpose_mul_of_injective` and
  `Matrix.PosDef.mul_mul_transpose_of_injective`: congruence preservation of positive definiteness
  for injective linear maps.
* `Matrix.PosDef.fromBlocks_lowerLeft_eq`: lower-left block transpose identity for
  positive-definite block matrices.
* `Matrix.PosDef.mul_nonsing_inv_self` and `Matrix.PosDef.nonsing_inv_mul_self`: two-sided
  nonsingular inverse identities for positive-definite real matrices.
* `Matrix.PosDef.schurComplement₂₂`, `Matrix.PosDef.schurComplement₁₁`,
  `Matrix.PosDef.fromBlocks_inv_eq`, and `Matrix.PosDef.inv_schurComplement₁₁_eq`: Schur
  complement positive definiteness, explicit `2 × 2` block inversion (Banachiewicz formula), and
  the Woodbury matrix identity.
* `Matrix.PosDef.reindexFinTwoBlock`, `Matrix.reindexFinTwoBlock_inv`, and
  `Matrix.kronecker_block_congruence`: positive-definiteness preservation, inverse commutation,
  and Kronecker-block congruence expansion for `Fin 2 × ι` matrices.

## References

* F. Zhang, *The Schur Complement and Its Applications*, Numerical Methods and Algorithms **4**,
  Springer, New York, 2005, doi:10.1007/b105056.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University
  Press, Baltimore, 2012, doi:10.56021/9781421407944.
* D. V. Ouellette, *Schur complements and statistics*, Linear Algebra Appl. **36** (1981),
  187–295, doi:10.1016/0024-3795(81)90232-9.
* Marcelo J. Moreira, Geert Ridder, Mahrad Sharifvaghefi, *Power Bounds and Efficiency Loss for
  Asymptotically Optimal Tests in IV Regression*, arXiv:2603.21004 (2026) (source licensed under
  CC BY 4.0).

## Tags

matrix, positive definite, Schur complement, Woodbury identity, block inverse, Kronecker product
-/

public section

open scoped Kronecker Matrix

namespace Matrix

section CongruenceAndSchur

/-- Congruence `Aᵀ * M * A` preserves positive definiteness whenever `A` is injective on vectors. -/
theorem PosDef.mul_transpose_mul_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {A : Matrix ι κ ℝ}
    (hA : Function.Injective A.mulVec) : (Aᵀ * M * A).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.conjTranspose_mul_mul_same hA

/-- Congruence `A * M * Aᵀ` preserves positive definiteness when `Aᵀ` is injective on vectors. -/
theorem PosDef.mul_mul_transpose_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {A : Matrix κ ι ℝ}
    (hA : Function.Injective Aᵀ.mulVec) : (A * M * Aᵀ).PosDef := by
  have h := hM.mul_transpose_mul_of_injective hA
  rwa [Matrix.transpose_transpose] at h

/-- If a `2 × 2` block matrix `fromBlocks A B C D` is positive definite, then `C = Bᵀ`. -/
theorem PosDef.fromBlocks_lowerLeft_eq {ι κ : Type*} {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {C : Matrix κ ι ℝ} {D : Matrix κ κ ℝ} (hM : (Matrix.fromBlocks A B C D).PosDef) :
    C = Bᵀ := by
  ext i j
  have hsym := hM.isHermitian.apply (Sum.inr i) (Sum.inl j)
  simpa [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁] using hsym.symm

/-- For a positive-definite real matrix `M`, `M * M⁻¹ = 1`. -/
theorem PosDef.mul_nonsing_inv_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit

/-- For a positive-definite real matrix `M`, `M⁻¹ * M = 1`. -/
theorem PosDef.nonsing_inv_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M hM.det_pos.ne'.isUnit

private lemma posDef_fromBlocks_topLeft {ι κ : Type*} {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {C : Matrix κ ι ℝ} {D : Matrix κ κ ℝ} (hM : (Matrix.fromBlocks A B C D).PosDef) :
    A.PosDef := by
  have heq : (Matrix.fromBlocks A B C D).submatrix Sum.inl Sum.inl = A := by
    ext i j; rfl
  rw [← heq]
  exact hM.submatrix Sum.inl_injective

private lemma posDef_fromBlocks_bottomRight {ι κ : Type*} {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {C : Matrix κ ι ℝ} {D : Matrix κ κ ℝ} (hM : (Matrix.fromBlocks A B C D).PosDef) :
    D.PosDef := by
  have heq : (Matrix.fromBlocks A B C D).submatrix Sum.inr Sum.inr = D := by
    ext i j; rfl
  rw [← heq]
  exact hM.submatrix Sum.inr_injective

/-- The lower-right Schur complement `D - C * A⁻¹ * B` of a positive-definite block matrix is
positive definite. -/
theorem PosDef.schurComplement₂₂ {ι κ : Type*} [Fintype ι] [Finite κ]
    [DecidableEq ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {C : Matrix κ ι ℝ} {D : Matrix κ κ ℝ} (hM : (Matrix.fromBlocks A B C D).PosDef) :
    (D - C * A⁻¹ * B).PosDef := by
  classical
  have := Fintype.ofFinite κ
  have hC : C = Bᴴ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.fromBlocks_lowerLeft_eq
  subst C
  have hA : A.PosDef := posDef_fromBlocks_topLeft hM
  obtain ⟨_⟩ := hA.isUnit.nonempty_invertible
  refine PosDef.of_dotProduct_mulVec_pos
    ((IsHermitian.fromBlocks₁₁ B D hA.isHermitian).mp hM.isHermitian) ?_
  intro x hx
  -- Completing the square with this vector makes the first quadratic term zero.
  -- The second component is nonzero, so strict positivity of the block matrix applies.
  let z : ι ⊕ κ → ℝ := Sum.elim (-((A⁻¹ * B) *ᵥ x)) x
  have hz : z ≠ 0 := fun h ↦ hx (funext fun k ↦ congr_fun h (Sum.inr k))
  have h := hM.dotProduct_mulVec_pos hz
  dsimp only [z] at h
  rwa [dotProduct_mulVec, schur_complement_eq₁₁ B D _ _ hA.isHermitian, neg_add_cancel,
    dotProduct_zero, zero_add, ← dotProduct_mulVec] at h

/-- The upper-left Schur complement `A - B * D⁻¹ * C` of a positive-definite block matrix is
positive definite. -/
theorem PosDef.schurComplement₁₁ {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {C : Matrix κ ι ℝ} {D : Matrix κ κ ℝ} (hM : (Matrix.fromBlocks A B C D).PosDef) :
    (A - B * D⁻¹ * C).PosDef := by
  have hs : ((Matrix.fromBlocks A B C D).submatrix Sum.swap Sum.swap).PosDef :=
    hM.submatrix (Equiv.sumComm κ ι).injective
  rw [Matrix.fromBlocks_submatrix_sum_swap_sum_swap] at hs
  exact hs.schurComplement₂₂

private lemma schur_cross_inv_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : Matrix ι κ ℝ)
    (C : Matrix κ ι ℝ) {D : Matrix κ κ ℝ} (hD : D.PosDef)
    (hS₂₂ : (D - C * A⁻¹ * B).PosDef) (hS₁₁ : (A - B * D⁻¹ * C).PosDef) :
    D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ = (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹ := by
  have hAA' : A⁻¹ * A = 1 := hA.nonsing_inv_mul_self
  have hDD : D * D⁻¹ = 1 := hD.mul_nonsing_inv_self
  have hS₂₂' : (D - C * A⁻¹ * B)⁻¹ * (D - C * A⁻¹ * B) = 1 := hS₂₂.nonsing_inv_mul_self
  have hS₁₁_inv : (A - B * D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹ = 1 := hS₁₁.mul_nonsing_inv_self
  have hinter : (D - C * A⁻¹ * B) * (D⁻¹ * C) = (C * A⁻¹) * (A - B * D⁻¹ * C) := by
    calc
      (D - C * A⁻¹ * B) * (D⁻¹ * C)
          = D * D⁻¹ * C - C * A⁻¹ * B * D⁻¹ * C := by
              rw [Matrix.sub_mul]
              simp only [Matrix.mul_assoc]
      _ = C * A⁻¹ * A - C * A⁻¹ * (B * D⁻¹ * C) := by
            rw [hDD, Matrix.one_mul, Matrix.mul_assoc C A⁻¹ A, hAA', Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (C * A⁻¹) * (A - B * D⁻¹ * C) := by
            rw [Matrix.mul_sub]
  calc
    D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹
        = ((D - C * A⁻¹ * B)⁻¹ * (D - C * A⁻¹ * B)) * (D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹ := by
            rw [hS₂₂', Matrix.one_mul]
    _ = (D - C * A⁻¹ * B)⁻¹ * ((D - C * A⁻¹ * B) * (D⁻¹ * C)) * (A - B * D⁻¹ * C)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (D - C * A⁻¹ * B)⁻¹ * ((C * A⁻¹) * (A - B * D⁻¹ * C)) * (A - B * D⁻¹ * C)⁻¹ := by
          rw [hinter]
    _ = (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹ * ((A - B * D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹ := by
          rw [hS₁₁_inv, Matrix.mul_one]

/-- Explicit `2 × 2` block inverse of a positive-definite block matrix in terms of Schur
complements. -/
theorem PosDef.fromBlocks_inv_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {C : Matrix κ ι ℝ} {D : Matrix κ κ ℝ} (hM : (Matrix.fromBlocks A B C D).PosDef) :
    (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks
        (A - B * D⁻¹ * C)⁻¹
        (-A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹)
        (-(D - C * A⁻¹ * B)⁻¹ * C * A⁻¹)
        (D - C * A⁻¹ * B)⁻¹ := by
  have hA : A.PosDef := posDef_fromBlocks_topLeft hM
  have hD : D.PosDef := posDef_fromBlocks_bottomRight hM
  have hS₂₂ : (D - C * A⁻¹ * B).PosDef := hM.schurComplement₂₂
  have hS₁₁ : (A - B * D⁻¹ * C).PosDef := hM.schurComplement₁₁
  have hAA : A * A⁻¹ = 1 := hA.mul_nonsing_inv_self
  have hDD : D * D⁻¹ = 1 := hD.mul_nonsing_inv_self
  have hS₂₂_inv : (D - C * A⁻¹ * B) * (D - C * A⁻¹ * B)⁻¹ = 1 := hS₂₂.mul_nonsing_inv_self
  have hS₁₁_inv : (A - B * D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹ = 1 := hS₁₁.mul_nonsing_inv_self
  have hcross : D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ = (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹ :=
    schur_cross_inv_eq hA B C hD hS₂₂ hS₁₁
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      A * (A - B * D⁻¹ * C)⁻¹ + B * (-(D - C * A⁻¹ * B)⁻¹ * C * A⁻¹)
          = ((A - B * D⁻¹ * C) + B * D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹ -
              B * ((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹) := by
              rw [sub_add_cancel]
              simp only [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg, Matrix.mul_assoc]
      _ = (A - B * D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹ +
            B * (D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹) -
            B * ((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹) := by
            rw [Matrix.add_mul]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS₁₁_inv, hcross, add_sub_cancel_right]
  · calc
      A * (-A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹) + B * (D - C * A⁻¹ * B)⁻¹
          = -(A * A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹) + B * (D - C * A⁻¹ * B)⁻¹ := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hAA, Matrix.one_mul, neg_add_cancel]
  · calc
      C * (A - B * D⁻¹ * C)⁻¹ + D * (-(D - C * A⁻¹ * B)⁻¹ * C * A⁻¹)
          = (D * D⁻¹) * C * (A - B * D⁻¹ * C)⁻¹ - D * ((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹) := by
              rw [hDD, Matrix.one_mul]
              simp only [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg, Matrix.mul_assoc]
      _ = D * (D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹) - D * ((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hcross, sub_self]
  · calc
      C * (-A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹) + D * (D - C * A⁻¹ * B)⁻¹
          = (D - C * A⁻¹ * B) * (D - C * A⁻¹ * B)⁻¹ := by
              rw [Matrix.sub_mul]
              simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_comm]
              rfl
      _ = 1 := hS₂₂_inv

/-- **Woodbury Matrix Identity**: for a positive-definite block matrix `fromBlocks A B C D`,
`(A - B * D⁻¹ * C)⁻¹ = A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹`. -/
theorem PosDef.inv_schurComplement₁₁_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {C : Matrix κ ι ℝ} {D : Matrix κ κ ℝ} (hM : (Matrix.fromBlocks A B C D).PosDef) :
    (A - B * D⁻¹ * C)⁻¹ =
      A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹ := by
  have hA : A.PosDef := posDef_fromBlocks_topLeft hM
  have hD : D.PosDef := posDef_fromBlocks_bottomRight hM
  have hS₂₂ : (D - C * A⁻¹ * B).PosDef := hM.schurComplement₂₂
  have hS₁₁ : (A - B * D⁻¹ * C).PosDef := hM.schurComplement₁₁
  have hAA' : A⁻¹ * A = 1 := hA.nonsing_inv_mul_self
  have hS₁₁_inv : (A - B * D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹ = 1 := hS₁₁.mul_nonsing_inv_self
  have hcross : D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ = (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹ :=
    schur_cross_inv_eq hA B C hD hS₂₂ hS₁₁
  calc
    (A - B * D⁻¹ * C)⁻¹
        = (A⁻¹ * A) * (A - B * D⁻¹ * C)⁻¹ := by rw [hAA', Matrix.one_mul]
    _ = A⁻¹ * (((A - B * D⁻¹ * C) + B * D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹) := by
          rw [sub_add_cancel]
          simp only [Matrix.mul_assoc]
    _ = A⁻¹ * ((A - B * D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹ +
          B * (D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹)) := by
          rw [Matrix.add_mul]
          simp only [Matrix.mul_assoc]
    _ = A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹ := by
          rw [hS₁₁_inv, hcross, Matrix.mul_add, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

end CongruenceAndSchur

section KroneckerBlocks

/-- Equivalence between `Fin 2 × ι` and `ι ⊕ ι` splitting a `2 × 2` block index into upper
(`0`) and lower (`1`) blocks. -/
def finTwoProdEquivSum (ι : Type*) : Fin 2 × ι ≃ ι ⊕ ι where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun s := Sum.elim (0, ·) (1, ·) s
  left_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  right_inv := by rintro (x | x) <;> rfl

/-- Pointwise evaluation of `finTwoProdEquivSum` at `0`. -/
@[simp, grind =]
lemma finTwoProdEquivSum_zero {ι : Type*} (x : ι) :
    finTwoProdEquivSum ι (0, x) = Sum.inl x := by rfl

/-- Pointwise evaluation of `finTwoProdEquivSum` at `1`. -/
@[simp, grind =]
lemma finTwoProdEquivSum_one {ι : Type*} (x : ι) :
    finTwoProdEquivSum ι (1, x) = Sum.inr x := by rfl

/-- Pointwise evaluation of `(finTwoProdEquivSum ι).symm` at `Sum.inl`. -/
@[simp, grind =]
lemma finTwoProdEquivSum_symm_inl {ι : Type*} (x : ι) :
    (finTwoProdEquivSum ι).symm (Sum.inl x) = (0, x) := by rfl

/-- Pointwise evaluation of `(finTwoProdEquivSum ι).symm` at `Sum.inr`. -/
@[simp, grind =]
lemma finTwoProdEquivSum_symm_inr {ι : Type*} (x : ι) :
    (finTwoProdEquivSum ι).symm (Sum.inr x) = (1, x) := by rfl

/-- Reindexing a `2 × 2` block matrix over `Fin 2 × ι` into `Matrix.fromBlocks` over `ι ⊕ ι`. -/
def reindexFinTwoBlock {ι : Type*} (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  M.reindex (finTwoProdEquivSum ι) (finTwoProdEquivSum ι)

/-- Definitional unfolding of `Matrix.reindexFinTwoBlock`. -/
lemma reindexFinTwoBlock_def {ι : Type*} (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) :
    reindexFinTwoBlock M = M.reindex (finTwoProdEquivSum ι) (finTwoProdEquivSum ι) := by rfl

/-- Entrywise evaluation of `Matrix.reindexFinTwoBlock`. -/
@[simp, grind =]
lemma reindexFinTwoBlock_apply {ι : Type*} (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ)
    (a b : ι ⊕ ι) :
    reindexFinTwoBlock M a b =
      M ((finTwoProdEquivSum ι).symm a) ((finTwoProdEquivSum ι).symm b) := by rfl

/-- Positive definiteness is preserved under reindexing into `2 × 2` block form. -/
theorem PosDef.reindexFinTwoBlock {ι : Type*} {M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ}
    (hM : M.PosDef) : (Matrix.reindexFinTwoBlock M).PosDef := by
  rw [reindexFinTwoBlock_def]
  exact hM.submatrix (finTwoProdEquivSum ι).symm.injective

/-- Block-form inverse of a `(Fin 2 × ι) × (Fin 2 × ι)` matrix commutes with
`reindexFinTwoBlock`. -/
theorem reindexFinTwoBlock_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) :
    (reindexFinTwoBlock M)⁻¹ = reindexFinTwoBlock M⁻¹ := by
  simp [reindexFinTwoBlock]

/-- Kronecker congruence of a `(Fin 2 × ι) × (Fin 2 × ι)` matrix with `Fin 2 × Unit` column
vectors `u` on the left and `v` on the right equals the block bilinear combination
`∑ a b : Fin 2, u a 0 * v b 0 • M.submatrix (a, ·) (b, ·)`. -/
theorem kronecker_block_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (u v : Matrix (Fin 2) Unit ℝ) :
    ((uᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * M * (v ⊗ₖ (1 : Matrix ι ι ℝ))).submatrix
        (fun i ↦ ((), i)) (fun j ↦ ((), j)) =
      (u 0 0 * v 0 0) • M.submatrix (0, ·) (0, ·) +
        (u 0 0 * v 1 0) • M.submatrix (0, ·) (1, ·) +
        (u 1 0 * v 0 0) • M.submatrix (1, ·) (0, ·) +
        (u 1 0 * v 1 0) • M.submatrix (1, ·) (1, ·) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq']
  ring

end KroneckerBlocks

end Matrix
