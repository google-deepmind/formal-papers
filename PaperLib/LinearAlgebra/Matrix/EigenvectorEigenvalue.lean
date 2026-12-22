/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.EigenvectorIdentity

/-!
# The Eigenvector-Eigenvalue Identity for Hermitian Matrices

This module re-exports the Denton–Parke–Tao–Zhang eigenvector–eigenvalue identity consolidated in
`PaperLib.LinearAlgebra.Matrix.EigenvectorIdentity` (`Matrix.adjugate_conj_of_mul_eq_one`,
`Matrix.IsHermitian.charmatrix_adjugate_diag_eq_sum`,
`Matrix.IsHermitian.eigenvector_eigenvalue_identity`,
`Matrix.IsHermitian.eigenvector_eigenvalue_identity_fin`, and
`Matrix.IsHermitian.eigenvectorBasis_eigenvalue_identity_fin`) and provides the compatibility
specialization `Matrix.IsHermitian.eigenvectorBasis_eigenvalue_identity`.

All proofs rely solely on standard Lean axioms.

## Main declarations

- `Matrix.IsHermitian.eigenvectorBasis_eigenvalue_identity`: canonical specialization of the
  eigenvector–eigenvalue identity to `hA.eigenvectorBasis` and `hA.eigenvalues`, factored directly
  onto `Matrix.IsHermitian.norm_sq_eigenvectorBasis_mul_prod_sub_eigenvalues`.

## References

- P. B. Denton, S. J. Parke, T. Tao, and X. Zhang, *Eigenvectors from eigenvalues: a survey of a
  basic identity in linear algebra*, Bull. Amer. Math. Soc. (N.S.) **59** (2022), no. 1, 31–58.
  DOI: 10.1090/bull/1722.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
  DOI: 10.1017/cbo9781139020411.
* Xuejun Guo, Xin Li, Zhengyu Tao, Tao Wei, *The eigenvectors-eigenvalues identity and Sun's
  conjectures on determinants and permanents*, arXiv:2206.02592 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace Matrix

namespace IsHermitian

section General

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical specialization of `eigenvector_eigenvalue_identity` to `hA.eigenvectorBasis` and
`hA.eigenvalues`. -/
theorem eigenvectorBasis_eigenvalue_identity {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (i j : ι) :
    ‖⇑(hA.eigenvectorBasis i) j‖ ^ 2 *
        ∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k) =
      ∏ k : {k : ι // k ≠ j}, (hA.eigenvalues i - (hA.submatrix Subtype.val).eigenvalues k) :=
  hA.norm_sq_eigenvectorBasis_mul_prod_sub_eigenvalues i j

end General

-- Non-vacuity witness on a non-diagonal `2 × 2` real symmetric matrix: both sides of
-- `eigenvectorBasis_eigenvalue_identity_fin` evaluate cleanly on the deleted diagonal minors.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := of ![![0, 1], ![1, 0]]
    ∃ hA : A.IsHermitian,
      ∀ i j : Fin 2,
        ‖⇑(hA.eigenvectorBasis i) j‖ ^ 2 *
            ∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k) =
          ∏ k : Fin 1, (hA.eigenvalues i - (hA.submatrix j.succAbove).eigenvalues k) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := of ![![0, 1], ![1, 0]]
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  exact ⟨hA, fun i j ↦ hA.eigenvectorBasis_eigenvalue_identity_fin i j⟩

end IsHermitian

-- Sharpness witness showing that the Hermitian / orthonormal-eigenbasis hypothesis cannot be
-- dropped: the non-Hermitian `2 × 2` matrix `![![1, 1], ![0, 2]]` has a basis of unit eigenvectors
-- `(1, 0)` and `(1/√2, 1/√2)` with eigenvalues `1, 2`, yet at `i = 1, j = 0` the
-- eigenvector-eigenvalue ratio gives `1/2 * (2 - 1) = 1/2 ≠ 0 = 2 - 2`.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := of ![![1, 1], ![0, 2]]
    let v : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1 / Real.sqrt 2, 1 / Real.sqrt 2]]
    let lam : Fin 2 → ℝ := ![1, 2]
    ¬ A.IsHermitian ∧
      (∀ i, ‖WithLp.toLp 2 (v i)‖ = 1) ∧
      (∀ i, A *ᵥ v i = lam i • v i) ∧
      (v 1 0) ^ 2 * (lam 1 - lam 0) ≠
        (lam 1 - (A.submatrix (Fin.succAbove 0) (Fin.succAbove 0)) 0 0) := by
  intro A v lam
  have hnotH : ¬ A.IsHermitian := by
    intro hH
    have h01 := congrFun (congrFun hH.eq 0) 1
    simp [A] at h01
  have hnorm : ∀ i, ‖WithLp.toLp 2 (v i)‖ = 1 := by
    intro i
    fin_cases i
    · simp [v, EuclideanSpace.norm_eq]
    · simp only [v, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs,
        sq_abs]
      change √((1 / √2) ^ 2 + (1 / √2) ^ 2) = 1
      have hsq : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hsq, Real.sqrt_one]
  have heig : ∀ i, A *ᵥ v i = lam i • v i := by
    intro i
    fin_cases i
    · ext r; fin_cases r <;> simp [A, v, lam, mulVec, dotProduct]
    · ext r; fin_cases r <;> simp [A, v, lam, mulVec, dotProduct]; ring
  have hneq : (v 1 0) ^ 2 * (lam 1 - lam 0) ≠
      (lam 1 - (A.submatrix (Fin.succAbove 0) (Fin.succAbove 0)) 0 0) := by
    simp only [v, lam, A, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one, Matrix.of_apply]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hnotH, hnorm, heig, hneq⟩

end Matrix
