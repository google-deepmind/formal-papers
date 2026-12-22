/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.ModelReduction.TensorDeimGrid

/-!
# Kronecker–Khatri–Rao Factorization and Inverse Formulas for TEIM

Factorization of the rectangular-grid TEIM selection and masking operators via Kronecker
commutation matrices, unconditional invertibility and explicit inverse formula for the vectorized
TEIM operator, equivalence between vectorized Khatri–Rao TEIM and fast two-sided DEIM
(`Matrix.teimInterp`), and concrete `Fin 2` non-vacuity and tie-breaking sharpness witnesses, all
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.teimCommMatrix`: canonical `(m₁ * m₂) × (m₁ * m₂)` Kronecker commutation matrix
  `P_{m₂, m₁}` reindexed to `Fin (m₁ * m₂)`.
* `Matrix.teimMaskMatrix`: square `(m₁ * m₂) × (m₁ * m₂)` vectorized TEIM operator matrix.

## Main results

* `Matrix.khatriRao_teimSelection_eq_kronecker`, `Matrix.teimMask_transpose_mul_eq`:
  Khatri–Rao-to-Kronecker collapse of TEIM selection and masking matrices.
* `Matrix.teimCommMatrix_def`, `Matrix.teimCommMatrix_apply`, `Matrix.teimMaskMatrix_def`,
  `Matrix.teimMaskMatrix_apply`, `Matrix.teimMaskMatrix_mulVec_vec`, `Matrix.teimMaskMatrix_eq`:
  definitional, entrywise, forward-action, and Kronecker-commutation identities.
* `Matrix.isUnit_teimMaskMatrix`, `Matrix.teimMaskMatrix_inv_eq`: unconditional invertibility and
  explicit closed-form inverse of `Matrix.teimMaskMatrix U V`.
* `Matrix.vec_teimInterp_of_isUnit`: equivalence between vectorized Khatri–Rao TEIM and fast
  two-sided DEIM (`Matrix.teimInterp`).
* `Matrix.tensorDeim_witness_fin_two`, `Matrix.tensorDeim_tie_breaking_sharpness_witness`:
  concrete `Fin 2` non-vacuity and deterministic tie-breaking sharpness witnesses.

## References

* Saifon Chaturantabut and Danny C. Sorensen, *Nonlinear Model Reduction via Discrete Empirical
  Interpolation*, SIAM J. Sci. Comput. **32** (2010), no. 5, 2737–2764,
  `doi:10.1137/090766498`.
* Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins
  University Press, Baltimore, MD, 2013, `doi:10.56021/9781421407944`,
  ISBN `978-1-4214-0794-4`.
* Brij Nandan Tripathi, Hanumant Singh Shekhawat, Seip Weiland, *Tensor-based empirical
  interpolation method and its application in model reduction*, arXiv:2410.21770 (2024) (source
  licensed under CC BY 4.0).

## Tags

TEIM, DEIM, Kronecker product, Khatri–Rao product, commutation matrix, model reduction
-/

public section

open scoped Kronecker Matrix

namespace Matrix

section TeimFactorization

private lemma kronecker_mul_kroneckerComm {R m n p q : Type*} [CommSemiring R]
    [Fintype m] [Fintype p] [Fintype n] [Fintype q]
    [DecidableEq m] [DecidableEq p] [DecidableEq n] [DecidableEq q]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B) * kroneckerComm R n q = kroneckerComm R m p * (B ⊗ₖ A) := by
  calc (A ⊗ₖ B) * kroneckerComm R n q
      = (kroneckerComm R m p * kroneckerComm R p m) * ((A ⊗ₖ B) * kroneckerComm R n q) := by
        rw [kroneckerComm_mul_self_swap, Matrix.one_mul]
    _ = kroneckerComm R m p *
          (kroneckerComm R p m * (A ⊗ₖ B) * kroneckerComm R n q) := by
        simp only [Matrix.mul_assoc]
    _ = kroneckerComm R m p * (B ⊗ₖ A) := by
        rw [kroneckerComm_mul_kronecker_mul]

/-- **Khatri–Rao to Kronecker collapse of TEIM selection matrices**:
`E₁ ⊙ₖᵣ E₂ = E₃ ⊗ₖ E₄` where `E₁, E₂` record the `m₁ * m₂` TEIM sample coordinates and
`E₃, E₄` are the 1D DEIM selection matrices of `U` and `V`. -/
theorem khatriRao_teimSelection_eq_kronecker {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {U : Matrix (Fin n₁) (Fin m₁) ℝ} {V : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU : LinearIndependent ℝ U.col) (hV : LinearIndependent ℝ V.col) :
    let E₁ : Matrix (Fin n₁) (Fin m₁ × Fin m₂) ℝ :=
      deimSelectionMatrix fun kl ↦ (teimIndices U V kl).1
    let E₂ : Matrix (Fin n₂) (Fin m₁ × Fin m₂) ℝ :=
      deimSelectionMatrix fun kl ↦ (teimIndices U V kl).2
    let E₃ : Matrix (Fin n₁) (Fin m₁) ℝ := deimSelectionMatrix (deimFirstIndices U)
    let E₄ : Matrix (Fin n₂) (Fin m₂) ℝ := deimSelectionMatrix (deimFirstIndices V)
    E₁ ⊙ₖᵣ E₂ = E₃ ⊗ₖ E₄ := by
  dsimp only
  ext ⟨i, j⟩ ⟨k, l⟩
  have hpt := teimIndices_eq_prod hU hV (k, l)
  simp only [khatriRao_apply, kroneckerMap_apply, deimSelectionMatrix_apply]
  rw [congrArg Prod.fst hpt, congrArg Prod.snd hpt]

/-- Factorization of the rectangular vectorized TEIM operator matrix
`((E₂ᵀ * V)ᵀ ⊙ₖᵣ (E₁ᵀ * U)ᵀ)ᵀ = (kroneckerComm ℝ (Fin m₂) (Fin m₁))ᵀ * ((E₄ᵀ * V) ⊗ₖ (E₃ᵀ * U))`. -/
theorem teimMask_transpose_mul_eq {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {U : Matrix (Fin n₁) (Fin m₁) ℝ} {V : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU : LinearIndependent ℝ U.col) (hV : LinearIndependent ℝ V.col) :
    let E₁ : Matrix (Fin n₁) (Fin m₁ × Fin m₂) ℝ :=
      deimSelectionMatrix fun kl ↦ (teimIndices U V kl).1
    let E₂ : Matrix (Fin n₂) (Fin m₁ × Fin m₂) ℝ :=
      deimSelectionMatrix fun kl ↦ (teimIndices U V kl).2
    let E₃ : Matrix (Fin n₁) (Fin m₁) ℝ := deimSelectionMatrix (deimFirstIndices U)
    let E₄ : Matrix (Fin n₂) (Fin m₂) ℝ := deimSelectionMatrix (deimFirstIndices V)
    ((E₂ᵀ * V)ᵀ ⊙ₖᵣ (E₁ᵀ * U)ᵀ)ᵀ =
      (kroneckerComm ℝ (Fin m₂) (Fin m₁))ᵀ * ((E₄ᵀ * V) ⊗ₖ (E₃ᵀ * U)) := by
  dsimp only
  let E₁ : Matrix (Fin n₁) (Fin m₁ × Fin m₂) ℝ :=
    deimSelectionMatrix fun kl ↦ (teimIndices U V kl).1
  let E₂ : Matrix (Fin n₂) (Fin m₁ × Fin m₂) ℝ :=
    deimSelectionMatrix fun kl ↦ (teimIndices U V kl).2
  let E₃ : Matrix (Fin n₁) (Fin m₁) ℝ := deimSelectionMatrix (deimFirstIndices U)
  let E₄ : Matrix (Fin n₂) (Fin m₂) ℝ := deimSelectionMatrix (deimFirstIndices V)
  calc ((E₂ᵀ * V)ᵀ ⊙ₖᵣ (E₁ᵀ * U)ᵀ)ᵀ
      = ((Vᵀ * E₂) ⊙ₖᵣ (Uᵀ * E₁))ᵀ := by simp only [transpose_mul, transpose_transpose]
    _ = ((Vᵀ ⊗ₖ Uᵀ) * (E₂ ⊙ₖᵣ E₁))ᵀ := by rw [mul_kronecker_mul_khatriRao]
    _ = ((Vᵀ ⊗ₖ Uᵀ) * (kroneckerComm ℝ (Fin n₂) (Fin n₁) * (E₁ ⊙ₖᵣ E₂)))ᵀ := by
        rw [kroneckerComm_mul_khatriRao]
    _ = ((kroneckerComm ℝ (Fin m₂) (Fin m₁) * (Uᵀ ⊗ₖ Vᵀ)) * (E₃ ⊗ₖ E₄))ᵀ := by
        rw [← Matrix.mul_assoc, kronecker_mul_kroneckerComm,
          khatriRao_teimSelection_eq_kronecker hU hV]
    _ = (kroneckerComm ℝ (Fin m₂) (Fin m₁) * ((Uᵀ * E₃) ⊗ₖ (Vᵀ * E₄)))ᵀ := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul]
    _ = ((E₃ᵀ * U) ⊗ₖ (E₄ᵀ * V)) * kroneckerComm ℝ (Fin m₁) (Fin m₂) := by
        rw [transpose_mul, transpose_kronecker, transpose_mul, transpose_mul,
          transpose_transpose, transpose_transpose, transpose_kroneckerComm]
    _ = (kroneckerComm ℝ (Fin m₂) (Fin m₁))ᵀ * ((E₄ᵀ * V) ⊗ₖ (E₃ᵀ * U)) := by
        rw [kronecker_mul_kroneckerComm, transpose_kroneckerComm]

/-- Canonical `(m₁ * m₂) × (m₁ * m₂)` Kronecker commutation matrix `P_{m₂ m₁}` reindexed to
`Fin (m₁ * m₂)`. -/
@[expose]
def teimCommMatrix (m₁ m₂ : ℕ) : Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) ℝ :=
  (kroneckerComm ℝ (Fin m₂) (Fin m₁)).submatrix
    (maskIndexEquiv m₁ m₂).symm finProdFinEquiv.symm

/-- Definitional expansion of `Matrix.teimCommMatrix`. -/
theorem teimCommMatrix_def (m₁ m₂ : ℕ) :
    teimCommMatrix m₁ m₂ = (kroneckerComm ℝ (Fin m₂) (Fin m₁)).submatrix
      (maskIndexEquiv m₁ m₂).symm finProdFinEquiv.symm := by rfl

/-- Entrywise evaluation of `Matrix.teimCommMatrix`. -/
@[simp, grind =]
theorem teimCommMatrix_apply (m₁ m₂ : ℕ) (i j : Fin (m₁ * m₂)) :
    teimCommMatrix m₁ m₂ i j =
      if ((maskIndexEquiv m₁ m₂).symm i).swap = finProdFinEquiv.symm j then 1 else 0 := by
  simp only [teimCommMatrix_def, submatrix_apply, finProdFinEquiv_symm_apply, kroneckerComm_apply]

/-- Square `(m₁ * m₂) × (m₁ * m₂)` vectorized TEIM operator matrix
`(((E₂ᵀ * V)ᵀ ⊙ₖᵣ (E₁ᵀ * U)ᵀ)ᵀ)` reindexed to `Fin (m₁ * m₂)`. -/
@[expose]
noncomputable def teimMaskMatrix {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ) :
    Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) ℝ :=
  let E₁ : Matrix (Fin n₁) (Fin m₁ × Fin m₂) ℝ :=
    deimSelectionMatrix fun kl ↦ (teimIndices U V kl).1
  let E₂ : Matrix (Fin n₂) (Fin m₁ × Fin m₂) ℝ :=
    deimSelectionMatrix fun kl ↦ (teimIndices U V kl).2
  (((E₂ᵀ * V)ᵀ ⊙ₖᵣ (E₁ᵀ * U)ᵀ)ᵀ).submatrix finProdFinEquiv.symm (maskIndexEquiv m₁ m₂).symm

/-- Definitional expansion of `Matrix.teimMaskMatrix`. -/
theorem teimMaskMatrix_def {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ) :
    teimMaskMatrix U V =
      (((deimSelectionMatrix fun kl ↦ (teimIndices U V kl).2)ᵀ * V)ᵀ ⊙ₖᵣ
        ((deimSelectionMatrix fun kl ↦ (teimIndices U V kl).1)ᵀ * U)ᵀ)ᵀ.submatrix
        finProdFinEquiv.symm (maskIndexEquiv m₁ m₂).symm := by rfl

/-- Entrywise evaluation of `Matrix.teimMaskMatrix`. -/
@[simp, grind =]
theorem teimMaskMatrix_apply {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (i j : Fin (m₁ * m₂)) :
    teimMaskMatrix U V i j =
      V (teimIndices U V (finProdFinEquiv.symm i)).2 ((maskIndexEquiv m₁ m₂).symm j).1 *
      U (teimIndices U V (finProdFinEquiv.symm i)).1 ((maskIndexEquiv m₁ m₂).symm j).2 := by
  simp only [teimMaskMatrix_def, transpose_deimSelectionMatrix_mul, transpose_submatrix,
    submatrix_apply, finProdFinEquiv_symm_apply, transpose_apply, khatriRao_apply, id_eq]

private lemma teimCommMatrix_transpose_mul_self (m₁ m₂ : ℕ) :
    (teimCommMatrix m₁ m₂)ᵀ * teimCommMatrix m₁ m₂ = 1 := by
  rw [teimCommMatrix_def, transpose_submatrix, transpose_kroneckerComm, submatrix_mul_equiv,
    kroneckerComm_mul_self_swap, submatrix_one_equiv]

private lemma teimCommMatrix_mul_transpose_self (m₁ m₂ : ℕ) :
    teimCommMatrix m₁ m₂ * (teimCommMatrix m₁ m₂)ᵀ = 1 := by
  rw [teimCommMatrix_def, transpose_submatrix, transpose_kroneckerComm, submatrix_mul_equiv,
    kroneckerComm_mul_self_swap, submatrix_one_equiv]

/-- Forward action of `Matrix.teimMaskMatrix U V` on vectorized reduced coefficients:
`teimMaskMatrix U V *ᵥ (X.vec ∘ (maskIndexEquiv m₁ m₂).symm) =
(matrixMask (teimIndicesSeq U V) (U * X * Vᵀ)).vec ∘ (maskIndexEquiv m₁ m₂).symm`. -/
theorem teimMaskMatrix_mulVec_vec {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (X : Matrix (Fin m₁) (Fin m₂) ℝ) :
    teimMaskMatrix U V *ᵥ (X.vec ∘ (maskIndexEquiv m₁ m₂).symm) =
      (matrixMask (teimIndicesSeq U V) (U * X * Vᵀ)).vec ∘ (maskIndexEquiv m₁ m₂).symm := by
  ext s
  have hm : (matrixMask (teimIndicesSeq U V) (U * X * Vᵀ)).vec ((maskIndexEquiv m₁ m₂).symm s) =
      ∑ lk : Fin m₂ × Fin m₁,
        (((deimSelectionMatrix fun kl ↦ (teimIndices U V kl).2)ᵀ * V)ᵀ ⊙ₖᵣ
          ((deimSelectionMatrix fun kl ↦ (teimIndices U V kl).1)ᵀ * U)ᵀ)ᵀ
          (finProdFinEquiv.symm s) lk * X.vec lk := by
    have hcongr := congrFun (maskVec_matrixMask_tensorSynthesisOp (teimIndicesSeq U V) U V X)
      (finProdFinEquiv.symm s)
    rw [maskVec_def, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply] at hcongr
    simpa only [vec, teimIndicesSeq_def, matrixMask_apply, Prod.mk.eta, Equiv.apply_symm_apply,
      teimIndices_def, Function.comp_apply, transpose_mul, transpose_transpose,
      finProdFinEquiv_symm_apply, transpose_apply, khatriRao_apply, tensorSynthesisOp_def,
      mulVec, dotProduct] using hcongr
  simp only [teimMaskMatrix_def, Function.comp_apply, mulVec, dotProduct, submatrix_apply]
  rw [hm]
  exact Fintype.sum_equiv (maskIndexEquiv m₁ m₂).symm _ _ fun _ ↦ rfl

/-- Kronecker-commutation factorization of `Matrix.teimMaskMatrix U V`:
`teimMaskMatrix U V = (teimCommMatrix m₁ m₂)ᵀ *
(((E₄ᵀ * V) ⊗ₖ (E₃ᵀ * U)).submatrix (maskIndexEquiv m₁ m₂).symm (maskIndexEquiv m₁ m₂).symm)`. -/
theorem teimMaskMatrix_eq {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {U : Matrix (Fin n₁) (Fin m₁) ℝ} {V : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU : LinearIndependent ℝ U.col) (hV : LinearIndependent ℝ V.col) :
    let E₃ : Matrix (Fin n₁) (Fin m₁) ℝ := deimSelectionMatrix (deimFirstIndices U)
    let E₄ : Matrix (Fin n₂) (Fin m₂) ℝ := deimSelectionMatrix (deimFirstIndices V)
    teimMaskMatrix U V = (teimCommMatrix m₁ m₂)ᵀ *
      (((E₄ᵀ * V) ⊗ₖ (E₃ᵀ * U)).submatrix
        (maskIndexEquiv m₁ m₂).symm (maskIndexEquiv m₁ m₂).symm) := by
  dsimp only
  rw [teimMaskMatrix_def, teimMask_transpose_mul_eq hU hV, teimCommMatrix_def, transpose_submatrix,
    submatrix_mul_equiv]

private lemma teimMaskMatrix_inv_mul {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {U : Matrix (Fin n₁) (Fin m₁) ℝ} {V : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU : LinearIndependent ℝ U.col) (hV : LinearIndependent ℝ V.col) :
    let E₃ : Matrix (Fin n₁) (Fin m₁) ℝ := deimSelectionMatrix (deimFirstIndices U)
    let E₄ : Matrix (Fin n₂) (Fin m₂) ℝ := deimSelectionMatrix (deimFirstIndices V)
    let e₂ := (maskIndexEquiv m₁ m₂).symm
    ((((E₄ᵀ * V)⁻¹ ⊗ₖ (E₃ᵀ * U)⁻¹).submatrix e₂ e₂) * teimCommMatrix m₁ m₂) *
        teimMaskMatrix U V = 1 ∧
      teimMaskMatrix U V *
        ((((E₄ᵀ * V)⁻¹ ⊗ₖ (E₃ᵀ * U)⁻¹).submatrix e₂ e₂) * teimCommMatrix m₁ m₂) = 1 := by
  intro E₃ E₄ e₂
  have hU3 := (isUnit_iff_isUnit_det _).mp
    (isUnit_transpose_deimSelectionMatrix_mul_deimFirstIndices hU)
  have hV4 := (isUnit_iff_isUnit_det _).mp
    (isUnit_transpose_deimSelectionMatrix_mul_deimFirstIndices hV)
  have hK_L : (((E₄ᵀ * V)⁻¹ ⊗ₖ (E₃ᵀ * U)⁻¹).submatrix e₂ e₂) *
      (((E₄ᵀ * V) ⊗ₖ (E₃ᵀ * U)).submatrix e₂ e₂) = 1 := by
    rw [submatrix_mul_equiv, ← mul_kronecker_mul, nonsing_inv_mul _ hV4, nonsing_inv_mul _ hU3,
      one_kronecker_one, submatrix_one_equiv]
  have hK_R : (((E₄ᵀ * V) ⊗ₖ (E₃ᵀ * U)).submatrix e₂ e₂) *
      (((E₄ᵀ * V)⁻¹ ⊗ₖ (E₃ᵀ * U)⁻¹).submatrix e₂ e₂) = 1 := by
    rw [submatrix_mul_equiv, ← mul_kronecker_mul, mul_nonsing_inv _ hV4, mul_nonsing_inv _ hU3,
      one_kronecker_one, submatrix_one_equiv]
  rw [teimMaskMatrix_eq hU hV]
  refine ⟨?_, ?_⟩
  · calc (((((E₄ᵀ * V)⁻¹ ⊗ₖ (E₃ᵀ * U)⁻¹).submatrix e₂ e₂) * teimCommMatrix m₁ m₂) *
          ((teimCommMatrix m₁ m₂)ᵀ * (((E₄ᵀ * V) ⊗ₖ (E₃ᵀ * U)).submatrix e₂ e₂)))
        = (((E₄ᵀ * V)⁻¹ ⊗ₖ (E₃ᵀ * U)⁻¹).submatrix e₂ e₂) *
            (teimCommMatrix m₁ m₂ * (teimCommMatrix m₁ m₂)ᵀ) *
            (((E₄ᵀ * V) ⊗ₖ (E₃ᵀ * U)).submatrix e₂ e₂) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [teimCommMatrix_mul_transpose_self, Matrix.mul_one, hK_L]
  · calc (((teimCommMatrix m₁ m₂)ᵀ * (((E₄ᵀ * V) ⊗ₖ (E₃ᵀ * U)).submatrix e₂ e₂)) *
          ((((E₄ᵀ * V)⁻¹ ⊗ₖ (E₃ᵀ * U)⁻¹).submatrix e₂ e₂) * teimCommMatrix m₁ m₂))
        = (teimCommMatrix m₁ m₂)ᵀ *
            ((((E₄ᵀ * V) ⊗ₖ (E₃ᵀ * U)).submatrix e₂ e₂) *
              (((E₄ᵀ * V)⁻¹ ⊗ₖ (E₃ᵀ * U)⁻¹).submatrix e₂ e₂)) *
            teimCommMatrix m₁ m₂ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hK_R, Matrix.mul_one, teimCommMatrix_transpose_mul_self]

/-- Unconditional invertibility of `Matrix.teimMaskMatrix U V` when `U.col` and `V.col` are
linearly independent. -/
theorem isUnit_teimMaskMatrix {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {U : Matrix (Fin n₁) (Fin m₁) ℝ} {V : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU : LinearIndependent ℝ U.col) (hV : LinearIndependent ℝ V.col) :
    IsUnit (teimMaskMatrix U V) := by
  obtain ⟨hL, hR⟩ := teimMaskMatrix_inv_mul hU hV
  exact ⟨⟨teimMaskMatrix U V, _, hR, hL⟩, rfl⟩

/-- **Inverse formula for the vectorized TEIM interpolation matrix**:
`(teimMaskMatrix U V)⁻¹ =
(((E₄ᵀ * V)⁻¹ ⊗ₖ (E₃ᵀ * U)⁻¹).submatrix (maskIndexEquiv m₁ m₂).symm (maskIndexEquiv m₁ m₂).symm) *
teimCommMatrix m₁ m₂`. -/
theorem teimMaskMatrix_inv_eq {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {U : Matrix (Fin n₁) (Fin m₁) ℝ} {V : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU : LinearIndependent ℝ U.col) (hV : LinearIndependent ℝ V.col) :
    let E₃ : Matrix (Fin n₁) (Fin m₁) ℝ := deimSelectionMatrix (deimFirstIndices U)
    let E₄ : Matrix (Fin n₂) (Fin m₂) ℝ := deimSelectionMatrix (deimFirstIndices V)
    (teimMaskMatrix U V)⁻¹ =
      (((E₄ᵀ * V)⁻¹ ⊗ₖ (E₃ᵀ * U)⁻¹).submatrix
        (maskIndexEquiv m₁ m₂).symm (maskIndexEquiv m₁ m₂).symm) * teimCommMatrix m₁ m₂ :=
  inv_eq_left_inv (teimMaskMatrix_inv_mul hU hV).1

/-- **Equivalence between vectorized Khatri–Rao TEIM and two-sided matrix `teimInterp`**:
for any `A : Matrix (Fin n₁) (Fin n₂) ℝ` and linearly independent `U.col`, `V.col`,
`(teimInterp U V E₃ E₄ A).vec =
(V ⊗ₖ U) *ᵥ (((teimMaskMatrix U V)⁻¹ *ᵥ
  ((matrixMask (teimIndicesSeq U V) A).vec ∘ (maskIndexEquiv m₁ m₂).symm)) ∘
  maskIndexEquiv m₁ m₂)`. -/
theorem vec_teimInterp_of_isUnit {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {U : Matrix (Fin n₁) (Fin m₁) ℝ} {V : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU : LinearIndependent ℝ U.col) (hV : LinearIndependent ℝ V.col)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    let E₃ : Matrix (Fin n₁) (Fin m₁) ℝ := deimSelectionMatrix (deimFirstIndices U)
    let E₄ : Matrix (Fin n₂) (Fin m₂) ℝ := deimSelectionMatrix (deimFirstIndices V)
    (teimInterp U V E₃ E₄ A).vec =
      (V ⊗ₖ U) *ᵥ (((teimMaskMatrix U V)⁻¹ *ᵥ
        ((matrixMask (teimIndicesSeq U V) A).vec ∘ (maskIndexEquiv m₁ m₂).symm)) ∘
        maskIndexEquiv m₁ m₂) := by
  dsimp only
  let E₃ : Matrix (Fin n₁) (Fin m₁) ℝ := deimSelectionMatrix (deimFirstIndices U)
  let E₄ : Matrix (Fin n₂) (Fin m₂) ℝ := deimSelectionMatrix (deimFirstIndices V)
  let v_mask : Fin (m₁ * m₂) → ℝ :=
    (matrixMask (teimIndicesSeq U V) A).vec ∘ (maskIndexEquiv m₁ m₂).symm
  -- Step 1: Identify `kroneckerComm` acting on `maskVec` with `(E₃ᵀ * A * E₄).vec`.
  have hcomm_mask :
      kroneckerComm ℝ (Fin m₂) (Fin m₁) *ᵥ maskVec (matrixMask (teimIndicesSeq U V) A) =
        (E₃ᵀ * A * E₄).vec := by
    ext ⟨l, k⟩
    rw [mulVec_kroneckerComm, Function.comp_apply, Prod.swap_prod_mk, maskVec_matrixMask_apply]
    have hpt := teimIndices_eq_prod hU hV (k, l)
    rw [teimIndicesSeq_def]
    change A ((teimIndices U V) (k, l)).1 ((teimIndices U V) (k, l)).2 = (E₃ᵀ * A * E₄) k l
    rw [hpt]
    simp only [Matrix.mul_apply, transpose_apply, deimSelectionMatrix_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
      E₃, E₄]
  -- Step 2: Reindex the commutation identity to `Fin (m₁ * m₂)`.
  have hcomm_sq :
      teimCommMatrix m₁ m₂ *ᵥ v_mask =
        (E₃ᵀ * A * E₄).vec ∘ (maskIndexEquiv m₁ m₂).symm := by
    ext t
    have hsub : (teimCommMatrix m₁ m₂ *ᵥ v_mask) t =
        (kroneckerComm ℝ (Fin m₂) (Fin m₁) *ᵥ
          maskVec (matrixMask (teimIndicesSeq U V) A)) ((maskIndexEquiv m₁ m₂).symm t) := by
      simp only [teimCommMatrix_def, maskVec_def, Function.comp_apply, mulVec, dotProduct,
        submatrix_apply, v_mask]
      refine (Fintype.sum_equiv finProdFinEquiv _ _ fun kl ↦ ?_).symm
      rw [Equiv.symm_apply_apply]
    rw [hsub, hcomm_mask, Function.comp_apply]
  -- Step 3: Apply the closed-form inverse `teimMaskMatrix_inv_eq` and unindex via `maskIndexEquiv`.
  have hinv_sq :
      ((teimMaskMatrix U V)⁻¹ *ᵥ v_mask) ∘ maskIndexEquiv m₁ m₂ =
        ((E₄ᵀ * V)⁻¹ ⊗ₖ (E₃ᵀ * U)⁻¹) *ᵥ (E₃ᵀ * A * E₄).vec := by
    rw [teimMaskMatrix_inv_eq hU hV, ← mulVec_mulVec, hcomm_sq]
    ext lk
    dsimp only [E₃, E₄]
    simp only [Function.comp_apply, mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply]
    refine Fintype.sum_equiv (maskIndexEquiv m₁ m₂).symm _ _ fun s ↦ ?_
    rfl
  -- Step 4: Collapse `(V ⊗ₖ U) * ((E₄ᵀ * V)⁻¹ ⊗ₖ (E₃ᵀ * U)⁻¹)` into `(teimInterp U V E₃ E₄ A).vec`.
  rw [hinv_sq, mulVec_mulVec, ← mul_kronecker_mul, kronecker_mulVec_vec]
  simp only [teimInterp_def, E₃, E₄, transpose_mul, Matrix.mul_assoc]

end TeimFactorization

section Witnesses

private lemma linearIndependent_col_fin_two_of_upper (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : M 0 0 ≠ 0) (h10 : M 1 0 = 0) (h11 : M 1 1 ≠ 0) :
    LinearIndependent ℝ M.col := by
  rw [← Matrix.mulVec_injective_iff]
  intro x y hxy
  have row0 : M 0 0 * x 0 + M 0 1 * x 1 = M 0 0 * y 0 + M 0 1 * y 1 := by
    simpa only [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 0
  have row1 : M 1 1 * x 1 = M 1 1 * y 1 := by
    simpa only [mulVec, dotProduct, Fin.sum_univ_two, h10, zero_mul, zero_add] using
      congrFun hxy 1
  have hx1 : x 1 = y 1 := mul_left_cancel₀ h11 row1
  have hx0 : x 0 = y 0 := mul_left_cancel₀ h00 (by linear_combination row0 - M 0 1 * hx1)
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

private lemma deimFirstArgmax_const_one_fin_two :
    deimFirstArgmax (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 :=
  Fin.ext (Nat.eq_zero_of_le_zero (Fin.val_le_of_le
    (@deimFirstArgmax_le_of_forall_le 2 _ (fun _ ↦ 1) 0 fun _ ↦ le_rfl)))

/-- Concrete `Fin 2 × Fin 2` witness instantiating greedy TEIM grid separation, unconditional
invertibility, and exact coordinate interpolation. -/
theorem tensorDeim_witness_fin_two :
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else 3)
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 2)
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 5 else 7) else (if j = 0 then 11 else 13)
    let E₃ := deimSelectionMatrix (deimFirstIndices U)
    let E₄ := deimSelectionMatrix (deimFirstIndices V)
    (teimIndices U V = fun kl ↦ (deimFirstIndices U kl.1, deimFirstIndices V kl.2)) ∧
      IsUnit (E₃ᵀ * U) ∧ IsUnit (E₄ᵀ * V) ∧
      (E₃ᵀ * teimInterp U V E₃ E₄ A * E₄ = E₃ᵀ * A * E₄) := by
  intro U V A E₃ E₄
  have hU : LinearIndependent ℝ U.col :=
    linearIndependent_col_fin_two_of_upper U
      (by simp only [U, of_apply, ↓reduceIte]; norm_num)
      (by simp only [U, of_apply, one_ne_zero, ↓reduceIte])
      (by simp only [U, of_apply, one_ne_zero, ↓reduceIte]; norm_num)
  have hV : LinearIndependent ℝ V.col :=
    linearIndependent_col_fin_two_of_upper V
      (by simp only [V, of_apply, ↓reduceIte]; norm_num)
      (by simp only [V, of_apply, one_ne_zero, ↓reduceIte])
      (by simp only [V, of_apply, one_ne_zero, ↓reduceIte]; norm_num)
  have h1 := isUnit_transpose_deimSelectionMatrix_mul_deimFirstIndices hU
  have h2 := isUnit_transpose_deimSelectionMatrix_mul_deimFirstIndices hV
  refine ⟨funext (teimIndices_eq_prod hU hV), h1, h2, transpose_mul_teimInterp_mul h1 h2 A⟩

/-- **Sharpness witness for deterministic tie-breaking in TEIM**: on `U = !![1, 1; 1, -1]` and
`V = !![1, 1; 1, 2]`, the first-step residual matrix `R₀ = u₀ v₀ᵀ = !![1, 1; 1, 1]` has four equal
maximizers `|R₀ i j| = 1`, while `R₁ = u₀ (v₁ - v₀)ᵀ = !![0, 1; 0, 1]` has two maximizers
`(0, 1)` and `(1, 1)` on rows `0` and `1`; deterministic smallest-index tie-breaking selects
`(0, 0)` and `(0, 1)` (preserving the rectangular grid), whereas arbitrary tie-breaking permits
`(0, 0)` followed by `(1, 1)`, breaking the rectangular grid. -/
theorem tensorDeim_tie_breaking_sharpness_witness :
    let u₀ : Fin 2 → ℝ := fun _ ↦ 1
    let v₀ : Fin 2 → ℝ := fun _ ↦ 1
    let v₁ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 2
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec u₀ v₀
    let R₁ : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec u₀ (v₁ - v₀)
    (|R₀ 0 0| = 1 ∧ |R₀ 1 0| = 1 ∧ |R₁ 0 1| = 1 ∧ |R₁ 1 1| = 1) ∧
      (∀ i j : Fin 2, |R₀ i j| ≤ 1 ∧ |R₁ i j| ≤ 1) ∧
      (deimFirstArgmaxMat R₀ = (0, 0) ∧ deimFirstArgmaxMat R₁ = (0, 1)) := by
  intro u₀ v₀ v₁ R₀ R₁
  have hu : u₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp only [Fin.isValue, Pi.zero_apply, one_ne_zero, u₀] at h0
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp only [Fin.isValue, Pi.zero_apply, one_ne_zero, v₀] at h0
  have hv₁ : v₁ - v₀ ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp only [Fin.isValue, Pi.sub_apply, one_ne_zero, ↓reduceIte, Pi.zero_apply, v₁, v₀] at h1
    norm_num at h1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun i j ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [Fin.isValue, vecMulVec_apply, mul_one, abs_one, R₀, u₀, v₀]
  · simp only [Fin.isValue, vecMulVec_apply, mul_one, abs_one, R₀, u₀, v₀]
  · simp only [Fin.isValue, vecMulVec_apply, Pi.sub_apply, one_ne_zero, ↓reduceIte, one_mul,
      R₁, u₀, v₁, v₀]
    norm_num
  · simp only [Fin.isValue, vecMulVec_apply, Pi.sub_apply, one_ne_zero, ↓reduceIte, one_mul,
      R₁, u₀, v₁, v₀]
    norm_num
  · simp only [vecMulVec_apply, mul_one, abs_one, le_rfl, R₀, u₀, v₀]
  · by_cases hj : j = 0
    · simp only [R₁, u₀, v₁, v₀, vecMulVec_apply, Pi.sub_apply, hj, ↓reduceIte, sub_self,
        mul_zero, abs_zero, zero_le_one]
    · simp only [R₁, u₀, v₁, v₀, vecMulVec_apply, Pi.sub_apply, hj, ↓reduceIte, one_mul]
      norm_num
  · rw [deimFirstArgmaxMat_vecMulVec hu hv₀, deimFirstArgmax_const_one_fin_two]
  · rw [deimFirstArgmaxMat_vecMulVec hu hv₁, deimFirstArgmax_const_one_fin_two]
    congr 1
    apply Fin.ext
    change (deimFirstArgmax (v₁ - v₀)).val = 1
    have hne : deimFirstArgmax (v₁ - v₀) ≠ 0 := by
      intro h0
      have hne0 := deimFirstArgmax_apply_ne_zero hv₁
      rw [h0] at hne0
      simp only [Fin.isValue, Pi.sub_apply, ↓reduceIte, sub_self, ne_eq, not_true_eq_false,
        v₁, v₀] at hne0
    omega

end Witnesses

end Matrix
