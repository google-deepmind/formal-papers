/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Complex Symmetric Matrices, Orthogonal Similarity, and Gantmacher Canonical Form

Reusable algebraic and spectral theory of symmetric matrices over algebraically closed fields of
characteristic not `2` and over `ℂ`, culminating in the Gantmacher canonical form under complex
orthogonal conjugation (`Q ∈ Matrix.orthogonalGroup (Fin n) ℂ`, `Q * Qᵀ = 1`) and complex
orthogonal diagonalization criteria. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Reversal (exchange) matrices (`PaperLib.Matrix.reversal`)**: the `k × k` anti-diagonal
   permutation matrix `J_k = PaperLib.Matrix.reversal k R` with `1` on the anti-diagonal
   (`i.rev = j`, equivalently `(i : ℕ) + (j : ℕ) + 1 = k`), its symmetry, involutivity
   `J_k * J_k = 1`, membership in `Matrix.orthogonalGroup`, and conjugation identity
   `J_k * T_k * J_k = T_kᵀ` on `TauCeti.superdiagonalShift k`.
2. **Gantmacher symmetric Jordan blocks (`Matrix.gantmacherNilpotentBlock`,
   `Matrix.gantmacherBlock`)**: the complex symmetric nilpotent model block
   `S_k = 2⁻¹ • ((1 - i J_k) * T_k * (1 + i J_k))` and shifted block `μ I_k + S_k`, their symmetry,
   collapse for `k = 0, 1`, explicit unit similarity `1 + i J_k` to `TauCeti.superdiagonalShift k`
   and `Matrix.upperJordanBlock k μ`, nilpotency `S_k ^ k = 0`, and characteristic polynomial
   `(X - C μ) ^ k`.
3. **Flattened block-diagonal transposition, orthogonality, and characteristic polynomials**:
   compatibility of `Matrix.sigmaBlockDiag` with transposition, `Matrix.IsSymm`,
   `Matrix.orthogonalGroup`, and `Matrix.charpoly`.
4. **Polynomial square roots of invertible matrices and orthogonal similarity of similar symmetric
   matrices**: Hensel–Newton quadratic lifting modulo `(X - C c) ^ m` (`c ≠ 0`), coprime
   factor-by-factor polynomial gluing `Matrix.exists_dvd_sq_sub_X_of_eval_zero_ne_zero`, Cayley–
   Hamilton polynomial square roots `Matrix.exists_aeval_sq_eq_of_isUnit`, and the Horn–Johnson /
   Gantmacher theorem `Matrix.IsSymm.exists_orthogonalGroup_conj_of_isSimilar` that two symmetric
   matrices over an algebraically closed field of characteristic not `2` are similar if and only if
   they are orthogonally similar (`A = Q * B * Qᵀ` with `Q ∈ Matrix.orthogonalGroup`).
5. **Gantmacher canonical form and distinct-eigenvalue orthogonal diagonalization**:
   `Matrix.IsSymm.exists_orthogonalGroup_gantmacherCanonicalForm` (every complex symmetric `n × n`
   matrix is complex orthogonally conjugate to a block-diagonal sum of `Matrix.gantmacherBlock`s),
   general diagonalizability transfer
   `Matrix.IsSymm.exists_orthogonalGroup_diagonal_of_isSimilar_diagonal`,
   separable block-size collapse `Matrix.gantmacherCanonicalForm_block_size_eq_one_of_separable` and
   `Matrix.sigmaBlockDiag_gantmacherBlock_eq_diagonal_of_eq_one`, and distinct-eigenvalue complex
   orthogonal diagonalization `Matrix.IsSymm.exists_orthogonalGroup_diagonal_of_separable_charpoly`.
6. **Sharpness and non-vacuity witnesses**: `Matrix.gantmacherNilpotentBlock 2` is complex
   symmetric, nonzero, nilpotent of index `2`, and not complex orthogonally (or even similarly)
   diagonalizable (`Matrix.not_exists_orthogonalGroup_diagonal_gantmacherNilpotentBlock_two`),
   whereas the non-diagonal complex symmetric matrix `PaperLib.Matrix.reversal 2 ℂ` has separable
   characteristic polynomial and is complex orthogonally diagonalizable
   (`Matrix.exists_orthogonalGroup_diagonal_reversal_two`).

## Main definitions

* `Matrix.gantmacherNilpotentBlock`: `k × k` complex symmetric nilpotent Gantmacher block `S_k`.
* `Matrix.gantmacherBlock`: `k × k` complex symmetric Gantmacher elementary block `μ I_k + S_k`.

## Main results

* `Matrix.reversal_apply_eq_ite_add`, `Matrix.reversal_isSymm`,
  `Matrix.transpose_superdiagonalShift_eq_reversal_conj`, `Matrix.reversal_mem_orthogonalGroup`:
  arithmetic, symmetry, shift-reversal, and orthogonality laws for `PaperLib.Matrix.reversal`.
* `Matrix.gantmacherNilpotentBlock_def`, `Matrix.gantmacherNilpotentBlock_eq_smul_add_sub`,
  `Matrix.gantmacherNilpotentBlock_apply`, `Matrix.transpose_gantmacherNilpotentBlock`,
  `Matrix.isSymm_gantmacherNilpotentBlock`, `Matrix.gantmacherNilpotentBlock_zero`,
  `Matrix.gantmacherNilpotentBlock_one`,
  `Matrix.isSimilar_gantmacherNilpotentBlock_superdiagonalShift`,
  `Matrix.gantmacherNilpotentBlock_pow_self`, `Matrix.isNilpotent_gantmacherNilpotentBlock`,
  `Matrix.charpoly_gantmacherNilpotentBlock`: symmetry, similarity to `TauCeti.superdiagonalShift`,
  nilpotency, and characteristic polynomial of `Matrix.gantmacherNilpotentBlock`.
* `Matrix.charpoly_upperJordanBlock`, `Matrix.gantmacherBlock_def`, `Matrix.gantmacherBlock_apply`,
  `Matrix.gantmacherBlock_zero_right`, `Matrix.gantmacherBlock_one`,
  `Matrix.transpose_gantmacherBlock`, `Matrix.isSymm_gantmacherBlock`,
  `Matrix.isSimilar_gantmacherBlock_upperJordanBlock`, `Matrix.charpoly_gantmacherBlock`:
  algebraic and spectral properties of `Matrix.gantmacherBlock`.
* `Matrix.transpose_sigmaBlockDiag`, `Matrix.isSymm_sigmaBlockDiag`,
  `Matrix.sigmaBlockDiag_mem_orthogonalGroup`, `Matrix.charpoly_sigmaBlockDiag`:
  block-diagonal compatibility with transposition, symmetry, orthogonality, and `Matrix.charpoly`.
* `Matrix.exists_dvd_sq_sub_X_of_eval_zero_ne_zero`, `Matrix.exists_aeval_sq_eq_of_isUnit`,
  `Matrix.IsSymm.aeval`, `Matrix.isSimilar_of_mem_orthogonalGroup_conj`,
  `Matrix.IsSymm.exists_orthogonalGroup_conj_of_isSimilar`,
  `Matrix.IsSymm.isSimilar_iff_exists_orthogonalGroup_conj`: polynomial matrix square roots and
  equivalence of similarity and orthogonal similarity for symmetric matrices.
* `Matrix.IsSymm.exists_orthogonalGroup_gantmacherCanonicalForm`,
  `Matrix.IsSymm.exists_orthogonalGroup_diagonal_of_isSimilar_diagonal`,
  `Matrix.gantmacherCanonicalForm_block_size_eq_one_of_separable`,
  `Matrix.sigmaBlockDiag_gantmacherBlock_eq_diagonal_of_eq_one`,
  `Matrix.separable_charpoly_diagonal_iff`,
  `Matrix.IsSymm.exists_orthogonalGroup_diagonal_of_separable_charpoly`: Gantmacher canonical
  form and orthogonal diagonalization criteria.
* `Matrix.gantmacherNilpotentBlock_two_ne_zero`,
  `Matrix.not_exists_isSimilar_diagonal_gantmacherNilpotentBlock_two`,
  `Matrix.not_exists_orthogonalGroup_diagonal_gantmacherNilpotentBlock_two`,
  `Matrix.exists_orthogonalGroup_diagonal_reversal_two`: `2 × 2` sharpness and non-vacuity
  witnesses.

## References

* F. R. Gantmacher, *The Theory of Matrices*, Vol. II, Chapter XI, §2, Chelsea Publishing,
  New York, 1959.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Theorem 4.4.27, ISBN 978-0-521-54823-6, `doi:10.1017/cbo9781139020411`.
* B. D. Craven, *Complex symmetric matrices*, J. Austral. Math. Soc. **10** (1969), 341–354,
  `doi:10.1017/s1446788700007588`.
* A. Bunse-Gerstner and W. B. Gragg, *Singular value decompositions of complex symmetric matrices*,
  J. Comput. Appl. Math. **21** (1988), no. 1, 41–54, `doi:10.1016/0377-0427(88)90386-x`.
* Zehua Lai, Lek-Heng Lim, Ke Ye, *Euclidean distance degree in manifold optimization*,
  arXiv:2502.10336 (2025) (source licensed under CC BY 4.0).

## Tags

complex symmetric matrix, orthogonal similarity, Gantmacher canonical form, matrix square root,
Hensel lifting
-/

public section

open scoped Polynomial

namespace Matrix

open PaperLib.Matrix (reversal reversal_apply reversal_transpose
  reversal_mul_superdiagonalShift_mul_reversal reversal_mul_self mul_reversal_apply
  reversal_mul_apply)

/-! ### 1. Reversal (exchange) matrices and shift reversal -/

section ReversalMatrix

section ZeroOne

variable {R : Type*} [Zero R] [One R]

/-- Arithmetic anti-diagonal characterization of `PaperLib.Matrix.reversal k R`: the `(i, j)`
entry is `1` if and only if `(i : ℕ) + (j : ℕ) + 1 = k`, and `0` otherwise. -/
theorem reversal_apply_eq_ite_add (k : ℕ) (i j : Fin k) :
    reversal k R i j = if (i : ℕ) + (j : ℕ) + 1 = k then 1 else 0 := by
  rw [reversal_apply]
  have hiff : i.rev = j ↔ (i : ℕ) + (j : ℕ) + 1 = k := by
    rw [Fin.ext_iff, Fin.val_rev]
    have := j.isLt
    omega
  simp [hiff]

/-- Every reversal matrix `PaperLib.Matrix.reversal k R` is symmetric. -/
theorem reversal_isSymm (k : ℕ) : (reversal k R).IsSymm :=
  reversal_transpose k R

end ZeroOne

section Semiring

variable {R : Type*} [Semiring R]

/-- The transpose of `TauCeti.superdiagonalShift k` equals its `PaperLib.Matrix.reversal k R`
conjugate. -/
theorem transpose_superdiagonalShift_eq_reversal_conj (k : ℕ) :
    (TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) R)ᵀ =
      reversal k R * TauCeti.superdiagonalShift k * reversal k R :=
  (reversal_mul_superdiagonalShift_mul_reversal k R).symm

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, `PaperLib.Matrix.reversal k R` belongs to
`Matrix.orthogonalGroup (Fin k) R`. -/
theorem reversal_mem_orthogonalGroup (k : ℕ) :
    reversal k R ∈ Matrix.orthogonalGroup (Fin k) R := by
  rw [Matrix.mem_orthogonalGroup_iff, reversal_transpose, reversal_mul_self]

end CommRing

end ReversalMatrix

/-! ### 2. Gantmacher symmetric nilpotent and elementary blocks -/

section GantmacherBlock

/-- The `k × k` complex symmetric nilpotent Gantmacher block
`S_k = 2⁻¹ • ((1 - i J_k) * T_k * (1 + i J_k))`, where `J_k = PaperLib.Matrix.reversal k ℂ` and
`T_k = TauCeti.superdiagonalShift k`. -/
@[expose] noncomputable def gantmacherNilpotentBlock (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  (2⁻¹ : ℂ) •
    ((1 - Complex.I • reversal k ℂ) *
      (TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) ℂ) *
      (1 + Complex.I • reversal k ℂ))

/-- Definitional expansion of `Matrix.gantmacherNilpotentBlock`. -/
theorem gantmacherNilpotentBlock_def (k : ℕ) :
    gantmacherNilpotentBlock k =
      (2⁻¹ : ℂ) •
        ((1 - Complex.I • reversal k ℂ) *
          (TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) ℂ) *
          (1 + Complex.I • reversal k ℂ)) :=
  rfl

private theorem one_add_I_reversal_mul_reversal (k : ℕ) :
    (1 + Complex.I • reversal k ℂ) * reversal k ℂ =
      Complex.I • (1 - Complex.I • reversal k ℂ) := by
  rw [add_mul, one_mul, smul_mul_assoc, reversal_mul_self, smul_sub, smul_smul,
    Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]

private theorem reversal_mul_one_sub_I_reversal (k : ℕ) :
    reversal k ℂ * (1 - Complex.I • reversal k ℂ) =
      (-Complex.I) • (1 + Complex.I • reversal k ℂ) := by
  rw [mul_sub, mul_one, mul_smul_comm, reversal_mul_self, smul_add, smul_smul,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, sub_eq_add_neg, add_comm]

private theorem one_add_smul_reversal_mul_one_sub (c : ℂ) (hc : c * c = -1) (k : ℕ) :
    (1 + c • reversal k ℂ) * (1 - c • reversal k ℂ) =
      (2 : ℂ) • 1 := by
  let J : Matrix (Fin k) (Fin k) ℂ := reversal k ℂ
  calc
    (1 + c • J) * (1 - c • J) = 1 - c • J + c • J - (c * c) • (J * J) := by
      rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
        add_sub_assoc]
    _ = (2 : ℂ) • 1 := by
      rw [sub_add_cancel, hc, reversal_mul_self, neg_one_smul, sub_neg_eq_add,
        ← two_smul ℂ (1 : Matrix (Fin k) (Fin k) ℂ)]

/-- Additive decomposition of `Matrix.gantmacherNilpotentBlock k` into real symmetric and imaginary
symmetric parts: `S_k = 2⁻¹ • (T_k + T_kᵀ + i • (T_k J_k - J_k T_k))`. -/
theorem gantmacherNilpotentBlock_eq_smul_add_sub (k : ℕ) :
    gantmacherNilpotentBlock k =
      (2⁻¹ : ℂ) •
        ((TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) ℂ) +
          (TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) ℂ)ᵀ +
          Complex.I •
            ((TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) ℂ) * reversal k ℂ -
              reversal k ℂ * (TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) ℂ))) := by
  let T : Matrix (Fin k) (Fin k) ℂ := TauCeti.superdiagonalShift k
  let J : Matrix (Fin k) (Fin k) ℂ := reversal k ℂ
  rw [gantmacherNilpotentBlock_def]
  congr 1
  calc
    (1 - Complex.I • J) * T * (1 + Complex.I • J) =
        (T - Complex.I • (J * T)) * (1 + Complex.I • J) := by
      rw [sub_mul, one_mul, smul_mul_assoc]
    _ = T + Complex.I • (T * J) - Complex.I • (J * T) -
          (Complex.I * Complex.I) • (J * T * J) := by
      rw [sub_mul, mul_add, mul_one, mul_smul_comm, mul_add, mul_one, smul_mul_assoc,
        mul_smul_comm, smul_smul, Matrix.mul_assoc J T J, sub_add_eq_sub_sub]
    _ = T + Tᵀ + Complex.I • (T * J - J * T) := by
      rw [Complex.I_mul_I, neg_one_smul, reversal_mul_superdiagonalShift_mul_reversal,
        smul_sub]
      abel

/-- Explicit entrywise formula for `Matrix.gantmacherNilpotentBlock k`. -/
@[grind =]
theorem gantmacherNilpotentBlock_apply (k : ℕ) (a b : Fin k) :
    gantmacherNilpotentBlock k a b =
      (2⁻¹ : ℂ) *
        ((if (b : ℕ) = (a : ℕ) + 1 then 1 else 0) +
          (if (a : ℕ) = (b : ℕ) + 1 then 1 else 0) +
          Complex.I *
            ((if (b.rev : ℕ) = (a : ℕ) + 1 then 1 else 0) -
              (if (b : ℕ) = (a.rev : ℕ) + 1 then 1 else 0))) := by
  rw [gantmacherNilpotentBlock_eq_smul_add_sub]
  simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, mul_reversal_apply,
    reversal_mul_apply, TauCeti.superdiagonalShift_apply]

/-- The transpose of `Matrix.gantmacherNilpotentBlock k` equals itself. -/
@[simp]
theorem transpose_gantmacherNilpotentBlock (k : ℕ) :
    (gantmacherNilpotentBlock k)ᵀ = gantmacherNilpotentBlock k := by
  let T : Matrix (Fin k) (Fin k) ℂ := TauCeti.superdiagonalShift k
  let J : Matrix (Fin k) (Fin k) ℂ := reversal k ℂ
  rw [gantmacherNilpotentBlock_def, transpose_smul]
  congr 1
  calc
    ((1 - Complex.I • J) * T * (1 + Complex.I • J))ᵀ =
        (1 + Complex.I • J)ᵀ * Tᵀ * (1 - Complex.I • J)ᵀ := by
      rw [transpose_mul, transpose_mul, Matrix.mul_assoc]
    _ = (1 + Complex.I • J) * (J * T * J) * (1 - Complex.I • J) := by
      rw [transpose_add, transpose_sub, transpose_one, transpose_smul, reversal_transpose,
        transpose_superdiagonalShift_eq_reversal_conj]
    _ = ((1 + Complex.I • J) * J) * T * (J * (1 - Complex.I • J)) := by
      simp only [Matrix.mul_assoc]
    _ = (Complex.I • (1 - Complex.I • J)) * T * ((-Complex.I) • (1 + Complex.I • J)) := by
      rw [one_add_I_reversal_mul_reversal,
        reversal_mul_one_sub_I_reversal]
    _ = (1 - Complex.I • J) * T * (1 + Complex.I • J) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, neg_mul, Complex.I_mul_I,
        neg_neg, one_smul]

/-- Every `Matrix.gantmacherNilpotentBlock k` is complex symmetric (`IsSymm`). -/
@[simp]
theorem isSymm_gantmacherNilpotentBlock (k : ℕ) : (gantmacherNilpotentBlock k).IsSymm :=
  transpose_gantmacherNilpotentBlock k

/-- On `Fin 0`, `Matrix.gantmacherNilpotentBlock 0` vanishes. -/
@[simp]
theorem gantmacherNilpotentBlock_zero : gantmacherNilpotentBlock 0 = 0 := by
  ext i; exact Fin.elim0 i

/-- On `Fin 1`, `Matrix.gantmacherNilpotentBlock 1` vanishes because the `1 × 1` superdiagonal shift
matrix is zero. -/
@[simp]
theorem gantmacherNilpotentBlock_one : gantmacherNilpotentBlock 1 = 0 := by
  have hT : (TauCeti.superdiagonalShift 1 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [TauCeti.superdiagonalShift_apply]
  rw [gantmacherNilpotentBlock_def, hT, mul_zero, zero_mul, smul_zero]

/-- Explicit invertible transition unit `1 + i J_k` with inverse `2⁻¹ • (1 - i J_k)` conjugating
`Matrix.gantmacherNilpotentBlock k` to `TauCeti.superdiagonalShift k`. -/
private noncomputable def gantmacherTransitionUnit (k : ℕ) : (Matrix (Fin k) (Fin k) ℂ)ˣ where
  val := 1 + Complex.I • reversal k ℂ
  inv := (2⁻¹ : ℂ) • (1 - Complex.I • reversal k ℂ)
  val_inv := by
    rw [mul_smul_comm, one_add_smul_reversal_mul_one_sub Complex.I Complex.I_mul_I, smul_smul]
    norm_num
  inv_val := by
    have hneg : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
    have h1 := one_add_smul_reversal_mul_one_sub (-Complex.I) hneg k
    rw [neg_smul, ← sub_eq_add_neg, sub_neg_eq_add] at h1
    rw [smul_mul_assoc, h1, smul_smul]
    norm_num

/-- `Matrix.gantmacherNilpotentBlock k` is similar to `TauCeti.superdiagonalShift k`. -/
theorem isSimilar_gantmacherNilpotentBlock_superdiagonalShift (k : ℕ) :
    IsSimilar (gantmacherNilpotentBlock k) (TauCeti.superdiagonalShift k) := by
  let P := gantmacherTransitionUnit k
  refine ⟨P, ?_⟩
  have hS : gantmacherNilpotentBlock k =
      P.inv * (TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) ℂ) * P.val := by
    dsimp only [P, gantmacherTransitionUnit]
    rw [gantmacherNilpotentBlock_def, smul_mul_assoc, smul_mul_assoc]
  rw [hS]
  calc
    P.val * (P.inv * TauCeti.superdiagonalShift k * P.val) * P.inv =
        (P.val * P.inv) * TauCeti.superdiagonalShift k * (P.val * P.inv) := by
      simp only [Matrix.mul_assoc]
    _ = TauCeti.superdiagonalShift k := by
      rw [P.val_inv, one_mul, mul_one]

/-- The `k`-th power of `Matrix.gantmacherNilpotentBlock k` vanishes. -/
@[simp]
theorem gantmacherNilpotentBlock_pow_self (k : ℕ) : gantmacherNilpotentBlock k ^ k = 0 := by
  have hsim := (isSimilar_gantmacherNilpotentBlock_superdiagonalShift k).pow k
  rw [PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero] at hsim
  exact hsim.eq_zero_of_isSimilar_zero

/-- `Matrix.gantmacherNilpotentBlock k` is nilpotent of index at most `k`. -/
theorem isNilpotent_gantmacherNilpotentBlock (k : ℕ) :
    IsNilpotent (gantmacherNilpotentBlock k) :=
  ⟨k, gantmacherNilpotentBlock_pow_self k⟩

/-- Over any commutative ring `R`, the characteristic polynomial of `Matrix.upperJordanBlock k μ`
is `(X - C μ) ^ k`. -/
@[simp]
theorem charpoly_upperJordanBlock {R : Type*} [CommRing R] (k : ℕ) (μ : R) :
    (upperJordanBlock k μ).charpoly = (Polynomial.X - Polynomial.C μ) ^ k := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (upperJordanBlock_isUpperTriangular k μ)]
  simp

/-- The characteristic polynomial of `Matrix.gantmacherNilpotentBlock k` is `X ^ k`. -/
@[simp]
theorem charpoly_gantmacherNilpotentBlock (k : ℕ) :
    (gantmacherNilpotentBlock k).charpoly = Polynomial.X ^ k := by
  rw [(isSimilar_gantmacherNilpotentBlock_superdiagonalShift k).charpoly_eq,
    ← upperJordanBlock_zero k, charpoly_upperJordanBlock, map_zero, sub_zero]

/-- The `k × k` complex symmetric Gantmacher block `μ I_k + S_k` with eigenvalue parameter `μ : ℂ`,
defined as `Matrix.scalar (Fin k) μ + Matrix.gantmacherNilpotentBlock k`. -/
@[expose] noncomputable def gantmacherBlock (k : ℕ) (μ : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.scalar (Fin k) μ + gantmacherNilpotentBlock k

/-- Definitional expansion of `Matrix.gantmacherBlock`. -/
theorem gantmacherBlock_def (k : ℕ) (μ : ℂ) :
    gantmacherBlock k μ = Matrix.scalar (Fin k) μ + gantmacherNilpotentBlock k :=
  rfl

/-- Entrywise expansion of `Matrix.gantmacherBlock k μ`. -/
@[grind =]
theorem gantmacherBlock_apply (k : ℕ) (μ : ℂ) (a b : Fin k) :
    gantmacherBlock k μ a b = (if a = b then μ else 0) + gantmacherNilpotentBlock k a b := by
  rw [gantmacherBlock_def, Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- At eigenvalue `0`, `Matrix.gantmacherBlock k 0` reduces to
`Matrix.gantmacherNilpotentBlock k`. -/
@[simp]
theorem gantmacherBlock_zero_right (k : ℕ) :
    gantmacherBlock k 0 = gantmacherNilpotentBlock k := by
  rw [gantmacherBlock_def, map_zero, zero_add]

/-- A `1 × 1` Gantmacher block is the diagonal matrix `Matrix.diagonal (fun _ ↦ μ)`. -/
@[simp]
theorem gantmacherBlock_one (μ : ℂ) :
    gantmacherBlock 1 μ = Matrix.diagonal (fun _ : Fin 1 ↦ μ) := by
  rw [gantmacherBlock_def, gantmacherNilpotentBlock_one, add_zero]
  rfl

/-- The transpose of `Matrix.gantmacherBlock k μ` equals itself. -/
@[simp]
theorem transpose_gantmacherBlock (k : ℕ) (μ : ℂ) :
    (gantmacherBlock k μ)ᵀ = gantmacherBlock k μ := by
  rw [gantmacherBlock_def, transpose_add, Matrix.scalar_apply, diagonal_transpose,
    transpose_gantmacherNilpotentBlock]

/-- Every `Matrix.gantmacherBlock k μ` is complex symmetric (`IsSymm`). -/
@[simp]
theorem isSymm_gantmacherBlock (k : ℕ) (μ : ℂ) : (gantmacherBlock k μ).IsSymm :=
  transpose_gantmacherBlock k μ

/-- `Matrix.gantmacherBlock k μ` is similar to the standard upper-triangular Jordan block
`Matrix.upperJordanBlock k μ`. -/
theorem isSimilar_gantmacherBlock_upperJordanBlock (k : ℕ) (μ : ℂ) :
    IsSimilar (gantmacherBlock k μ) (upperJordanBlock k μ) := by
  have h1 : gantmacherBlock k μ =
      gantmacherNilpotentBlock k + algebraMap ℂ (Matrix (Fin k) (Fin k) ℂ) μ := by
    rw [gantmacherBlock_def, add_comm]; rfl
  have h2 : upperJordanBlock k μ = (TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) ℂ) +
      algebraMap ℂ (Matrix (Fin k) (Fin k) ℂ) μ := by
    rw [upperJordanBlock_eq_algebraMap_add, add_comm]
  exact h1 ▸ h2 ▸ (isSimilar_gantmacherNilpotentBlock_superdiagonalShift k).add_algebraMap μ

/-- The characteristic polynomial of `Matrix.gantmacherBlock k μ` is `(X - C μ) ^ k`. -/
@[simp]
theorem charpoly_gantmacherBlock (k : ℕ) (μ : ℂ) :
    (gantmacherBlock k μ).charpoly = (Polynomial.X - Polynomial.C μ) ^ k := by
  rw [(isSimilar_gantmacherBlock_upperJordanBlock k μ).charpoly_eq, charpoly_upperJordanBlock]

end GantmacherBlock

/-! ### 3. Block-diagonal transposition, orthogonality, and characteristic polynomials -/

section SigmaBlockDiag

/-- Transposition commutes blockwise with `Matrix.sigmaBlockDiag`. -/
@[simp]
theorem transpose_sigmaBlockDiag {p n : ℕ} {R : Type*} [Zero R] (r : Fin p → ℕ)
    (hsum : ∑ j, r j = n) (B : ∀ j, Matrix (Fin (r j)) (Fin (r j)) R) :
    (sigmaBlockDiag r hsum B)ᵀ = sigmaBlockDiag r hsum (fun j ↦ (B j)ᵀ) := by
  rw [sigmaBlockDiag_def, sigmaBlockDiag_def, Matrix.reindex_apply, Matrix.reindex_apply,
    transpose_submatrix, blockDiagonal'_transpose]

/-- If every diagonal block `B j` is symmetric, then `Matrix.sigmaBlockDiag r hsum B` is
symmetric. -/
theorem isSymm_sigmaBlockDiag {p n : ℕ} {R : Type*} [Zero R] (r : Fin p → ℕ)
    (hsum : ∑ j, r j = n) {B : ∀ j, Matrix (Fin (r j)) (Fin (r j)) R}
    (hB : ∀ j, (B j).IsSymm) :
    (sigmaBlockDiag r hsum B).IsSymm := by
  rw [IsSymm, transpose_sigmaBlockDiag]
  exact congrArg (sigmaBlockDiag r hsum) (funext fun j ↦ (hB j).eq)

/-- If every block `Q j` belongs to `Matrix.orthogonalGroup (Fin (r j)) R`, then
`Matrix.sigmaBlockDiag r hsum Q` belongs to `Matrix.orthogonalGroup (Fin n) R`. -/
theorem sigmaBlockDiag_mem_orthogonalGroup {p n : ℕ} {R : Type*} [CommRing R] (r : Fin p → ℕ)
    (hsum : ∑ j, r j = n) {Q : ∀ j, Matrix (Fin (r j)) (Fin (r j)) R}
    (hQ : ∀ j, Q j ∈ Matrix.orthogonalGroup (Fin (r j)) R) :
    sigmaBlockDiag r hsum Q ∈ Matrix.orthogonalGroup (Fin n) R := by
  rw [Matrix.mem_orthogonalGroup_iff, transpose_sigmaBlockDiag, ← sigmaBlockDiag_mul]
  have h1 : (fun j ↦ Q j * (Q j)ᵀ) = 1 :=
    funext fun j ↦ (Matrix.mem_orthogonalGroup_iff _ _).mp (hQ j)
  rw [h1, sigmaBlockDiag_one]

/-- The characteristic polynomial of `Matrix.sigmaBlockDiag r hsum B` is the product of the
characteristic polynomials of the diagonal blocks `B j`. -/
theorem charpoly_sigmaBlockDiag {p n : ℕ} {R : Type*} [CommRing R] (r : Fin p → ℕ)
    (hsum : ∑ j, r j = n) (B : ∀ j, Matrix (Fin (r j)) (Fin (r j)) R) :
    (sigmaBlockDiag r hsum B).charpoly = ∏ j, (B j).charpoly := by
  rw [sigmaBlockDiag_def, Matrix.charpoly_reindex]
  have hcm : (Matrix.blockDiagonal' B).charmatrix =
      Matrix.blockDiagonal' (fun j ↦ (B j).charmatrix) := by
    refine Matrix.ext fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ ↦ ?_
    by_cases hj : j₁ = j₂
    · subst hj
      by_cases hi : i₁ = i₂
      · subst hi; simp [Matrix.charmatrix]
      · have hne : (⟨j₁, i₁⟩ : Σ j, Fin (r j)) ≠ ⟨j₁, i₂⟩ := fun h ↦
          hi (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        simp [Matrix.charmatrix, hi, hne]
    · have hne : (⟨j₁, i₁⟩ : Σ j, Fin (r j)) ≠ ⟨j₂, i₂⟩ := fun h ↦ hj (congrArg Sigma.fst h)
      rw [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hj,
        map_zero, sub_zero, Matrix.blockDiagonal'_apply_ne _ _ _ hj]
  rw [Matrix.charpoly, hcm, Matrix.det_blockDiagonal']; rfl

end SigmaBlockDiag

/-! ### 4. Polynomial square roots of invertible matrices and orthogonal similarity -/

section PolynomialSquareRoot

private theorem isCoprime_of_eval_ne_zero {K : Type*} [Field K] {p : K[X]} {c : K}
    (hp : p.eval c ≠ 0) : IsCoprime p (Polynomial.X - Polynomial.C c) := by
  obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := p) (a := c)
  refine ⟨Polynomial.C (p.eval c)⁻¹, -Polynomial.C (p.eval c)⁻¹ * q, ?_⟩
  calc
    Polynomial.C (p.eval c)⁻¹ * p + (-Polynomial.C (p.eval c)⁻¹ * q) *
        (Polynomial.X - Polynomial.C c) =
        Polynomial.C (p.eval c)⁻¹ * (p - (Polynomial.X - Polynomial.C c) * q) := by
      ring
    _ = Polynomial.C (p.eval c)⁻¹ * Polynomial.C (p.eval c) := by
      rw [← hq, sub_sub_cancel]
    _ = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hp, map_one]

/-- Hensel–Newton quadratic lifting: for `c ≠ 0` and `μ ^ 2 = c` in a field of characteristic not
`2`, every power `(X - C c) ^ (2 ^ j)` admits a polynomial square root of `X` taking value `μ` at
`c`. -/
private theorem exists_pow_two_pow_dvd_sq_sub_X {K : Type*} [Field K] [NeZero (2 : K)]
    {c μ : K} (hc : c ≠ 0) (hμ : c = μ * μ) (j : ℕ) :
    ∃ p : K[X], (Polynomial.X - Polynomial.C c) ^ (2 ^ j) ∣ (p ^ 2 - Polynomial.X) ∧
      p.eval c = μ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hμ0 : μ ≠ 0 := fun h0 ↦ hc (by rw [hμ, h0, mul_zero])
  induction j with
  | zero =>
    refine ⟨Polynomial.C μ, ?_, Polynomial.eval_C⟩
    rw [pow_zero, pow_one]
    refine ⟨-1, ?_⟩
    rw [sq, ← map_mul, ← hμ]
    ring
  | succ j ih =>
    obtain ⟨p, ⟨r, hr⟩, hpeval⟩ := ih
    let T : K[X] := (Polynomial.X - Polynomial.C c) ^ (2 ^ j)
    have hcop : IsCoprime p T :=
      (isCoprime_of_eval_ne_zero (hpeval ▸ hμ0)).pow_right
    obtain ⟨u, v, huv⟩ := hcop
    let p' : K[X] := p - Polynomial.C (2⁻¹ : K) * u * (p ^ 2 - Polynomial.X)
    have hp2_eval : (p ^ 2 - Polynomial.X).eval c = 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hpeval, sq, ← hμ, sub_self]
    refine ⟨p', ?_, ?_⟩
    · have h2inv : Polynomial.C (2 : K) * Polynomial.C (2⁻¹ : K) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ h2, map_one]
      rw [show (Polynomial.X - Polynomial.C c) ^ (2 ^ (j + 1)) = T ^ 2 by
        dsimp [T]; rw [pow_succ, pow_mul]]
      refine ⟨v * r + Polynomial.C (2⁻¹ : K) ^ 2 * u ^ 2 * r ^ 2, ?_⟩
      have h1 : 1 - u * p = v * T := by
        calc 1 - u * p = (u * p + v * T) - u * p := by rw [huv]
          _ = v * T := add_sub_cancel_left _ _
      calc
        p' ^ 2 - Polynomial.X = (p ^ 2 - Polynomial.X) -
            (Polynomial.C (2 : K) * Polynomial.C (2⁻¹ : K)) * u * p * (p ^ 2 - Polynomial.X) +
            Polynomial.C (2⁻¹ : K) ^ 2 * u ^ 2 * (p ^ 2 - Polynomial.X) ^ 2 := by
          dsimp only [p']; rw [Polynomial.C_ofNat]; ring
        _ = (1 - u * p) * (T * r) + Polynomial.C (2⁻¹ : K) ^ 2 * u ^ 2 * (T * r) ^ 2 := by
          rw [h2inv, one_mul, hr]; ring
        _ = T ^ 2 * (v * r + Polynomial.C (2⁻¹ : K) ^ 2 * u ^ 2 * r ^ 2) := by rw [h1]; ring
    · dsimp only [p']
      rw [Polynomial.eval_sub, Polynomial.eval_mul, hp2_eval, mul_zero, sub_zero, hpeval]

private theorem exists_pow_dvd_sq_sub_X {K : Type*} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {c : K} (hc : c ≠ 0) (m : ℕ) :
    ∃ q : K[X], (Polynomial.X - Polynomial.C c) ^ m ∣ (q ^ 2 - Polynomial.X) := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.isSquare c
  obtain ⟨p, hp, -⟩ := exists_pow_two_pow_dvd_sq_sub_X hc hμ m
  exact ⟨p, (pow_dvd_pow _ m.lt_two_pow_self.le).trans hp⟩

private theorem dvd_sq_sub_X_of_dvd_sub {R : Type*} [CommRing R] {A q q₁ : R[X]}
    (hdiff : A ∣ q - q₁) (hq₁ : A ∣ q₁ ^ 2 - Polynomial.X) : A ∣ q ^ 2 - Polynomial.X := by
  have hsq : A ∣ q ^ 2 - q₁ ^ 2 := sq_sub_sq q q₁ ▸ dvd_mul_of_dvd_right hdiff _
  have hsum : q ^ 2 - Polynomial.X = (q ^ 2 - q₁ ^ 2) + (q₁ ^ 2 - Polynomial.X) := by ring
  exact hsum ▸ dvd_add hsq hq₁

private theorem dvd_sq_sub_X_glue {R : Type*} [CommRing R] {A g q₁ q₂ : R[X]}
    (hcop : IsCoprime A g) (hq₁ : A ∣ q₁ ^ 2 - Polynomial.X) (hq₂ : g ∣ q₂ ^ 2 - Polynomial.X) :
    ∃ q : R[X], A * g ∣ q ^ 2 - Polynomial.X := by
  have ⟨u, v, huv⟩ := hcop
  let q : R[X] := u * A * q₂ + v * g * q₁
  have hdvdA : A ∣ q - q₁ := ⟨u * (q₂ - q₁), by
    calc q - q₁ = u * A * q₂ + (u * A + v * g - u * A - 1) * q₁ := by dsimp only [q]; ring
      _ = u * A * q₂ + (1 - u * A - 1) * q₁ := by rw [huv]
      _ = A * (u * (q₂ - q₁)) := by ring⟩
  have hdvdg : g ∣ q - q₂ := ⟨v * (q₁ - q₂), by
    calc q - q₂ = (u * A + v * g - v * g - 1) * q₂ + v * g * q₁ := by dsimp only [q]; ring
      _ = (1 - v * g - 1) * q₂ + v * g * q₁ := by rw [huv]
      _ = g * (v * (q₁ - q₂)) := by ring⟩
  exact ⟨q, IsCoprime.mul_dvd hcop (dvd_sq_sub_X_of_dvd_sub hdvdA hq₁)
    (dvd_sq_sub_X_of_dvd_sub hdvdg hq₂)⟩

/-- Over an algebraically closed field of characteristic not `2`, every polynomial `f : K[X]` with
`f.eval 0 ≠ 0` divides `q ^ 2 - X` for some polynomial `q : K[X]`. -/
theorem exists_dvd_sq_sub_X_of_eval_zero_ne_zero {K : Type*} [Field K] [IsAlgClosed K]
    [NeZero (2 : K)] {f : K[X]} (hf0 : f.eval 0 ≠ 0) :
    ∃ q : K[X], f ∣ (q ^ 2 - Polynomial.X) := by
  suffices h : ∀ d : ℕ, ∀ f : K[X], f.natDegree = d → f.eval 0 ≠ 0 →
      ∃ q : K[X], f ∣ (q ^ 2 - Polynomial.X) from h f.natDegree f rfl hf0
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro f hdeg hf0
    have hf_ne : f ≠ 0 := fun h ↦ hf0 (by rw [h, Polynomial.eval_zero])
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · -- Step 1: Constant nonzero polynomials are units.
      refine ⟨0, (Polynomial.isUnit_iff.mpr ⟨f.coeff 0,
        isUnit_iff_ne_zero.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero]),
        (Polynomial.eq_C_of_natDegree_eq_zero hdeg).symm⟩).dvd⟩
    · -- Step 2: Split off a prime-power factor `(X - C c) ^ m` at a nonzero root `c`.
      obtain ⟨c, hc_root⟩ :=
        IsAlgClosed.exists_root f (Polynomial.natDegree_pos_iff_degree_pos.mp (hdeg ▸ hdpos)).ne'
      have hc0 : c ≠ 0 := fun h ↦ hf0 (by rwa [Polynomial.IsRoot.def, h] at hc_root)
      let m := f.rootMultiplicity c
      have hm_pos : 0 < m := (Polynomial.rootMultiplicity_pos hf_ne).mpr hc_root
      obtain ⟨g, hfg, hndvd⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf_ne c
      have hg_ne : g ≠ 0 := fun h ↦ hf_ne (by rw [hfg, h, mul_zero])
      have hgeval0 : g.eval 0 ≠ 0 := fun hg0 ↦
        hf0 (by rw [hfg, Polynomial.eval_mul, hg0, mul_zero])
      have hgevalc : g.eval c ≠ 0 := by
        rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hndvd
      have hg_deg : g.natDegree < d := by
        have hsum_deg := hfg ▸ Polynomial.natDegree_mul
          (pow_ne_zero m (Polynomial.X_sub_C_ne_zero c)) hg_ne
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, hdeg] at hsum_deg
        omega
      -- Step 3: Solve modulo `(X - C c) ^ m` and `g`, then glue via Bézout coprimality.
      obtain ⟨q₁, hq₁⟩ := exists_pow_dvd_sq_sub_X hc0 m
      obtain ⟨q₂, hq₂⟩ := ih g.natDegree hg_deg g rfl hgeval0
      have hcop : IsCoprime ((Polynomial.X - Polynomial.C c) ^ m) g :=
        (isCoprime_of_eval_ne_zero hgevalc).symm.pow_left
      obtain ⟨q, hq⟩ := dvd_sq_sub_X_glue hcop hq₁ hq₂
      exact ⟨q, hfg ▸ hq⟩

/-- **Polynomial square root of an invertible matrix.** Over an algebraically closed field `K` of
characteristic not `2`, every invertible square matrix `M` admits a polynomial `q : K[X]` satisfying
`(Polynomial.aeval M q) ^ 2 = M`. -/
theorem exists_aeval_sq_eq_of_isUnit {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [IsAlgClosed K] [NeZero (2 : K)] {M : Matrix ι ι K} (hM : IsUnit M) :
    ∃ q : K[X], Polynomial.aeval M q ^ 2 = M := by
  have hdet : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have heval0 : M.charpoly.eval 0 ≠ 0 := by
    intro h0
    apply hdet
    rw [Matrix.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero, h0, mul_zero]
  obtain ⟨q, r, hqr⟩ := exists_dvd_sq_sub_X_of_eval_zero_ne_zero heval0
  refine ⟨q, ?_⟩
  have haeval := congrArg (Polynomial.aeval M) hqr
  rw [map_sub, map_pow, Polynomial.aeval_X, map_mul, Matrix.aeval_self_charpoly, zero_mul] at haeval
  exact sub_eq_zero.mp haeval

/-- Evaluating any polynomial on a symmetric matrix over a commutative semiring yields a symmetric
matrix. -/
theorem IsSymm.aeval {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {M : Matrix ι ι R} (hM : M.IsSymm) (q : R[X]) :
    (Polynomial.aeval M q).IsSymm := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial m c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (hM.pow m).smul c

private theorem commute_aeval_left {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {M B : Matrix ι ι R} (hMB : Commute M B) (q : R[X]) :
    Commute (Polynomial.aeval M q) B := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | monomial m c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    exact (Algebra.commute_algebraMap_left c B).mul_left (hMB.pow_left m)

/-- Conjugation by an orthogonal matrix `Q ∈ Matrix.orthogonalGroup ι R` is a similarity
transformation. -/
theorem isSimilar_of_mem_orthogonalGroup_conj {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {Q B : Matrix ι ι R} (hQ : Q ∈ Matrix.orthogonalGroup ι R) :
    IsSimilar (Q * B * Qᵀ) B := by
  let U : (Matrix ι ι R)ˣ :=
    ⟨Qᵀ, Q, (Matrix.mem_orthogonalGroup_iff' ι R).mp hQ,
      (Matrix.mem_orthogonalGroup_iff ι R).mp hQ⟩
  refine ⟨U, ?_⟩
  calc
    Qᵀ * (Q * B * Qᵀ) * Q = (Qᵀ * Q) * B * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [(Matrix.mem_orthogonalGroup_iff' ι R).mp hQ, one_mul, mul_one]

/-- **Orthogonal similarity of similar symmetric matrices** (Gantmacher; Horn–Johnson). Over an
algebraically closed field `K` of characteristic not `2`, if two symmetric matrices `A, B` are
similar (`Matrix.IsSimilar A B`), then there exists an orthogonal matrix
`Q ∈ Matrix.orthogonalGroup ι K` such that `A = Q * B * Qᵀ`. -/
theorem IsSymm.exists_orthogonalGroup_conj_of_isSimilar {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [IsAlgClosed K] [NeZero (2 : K)] {A B : Matrix ι ι K}
    (hA : A.IsSymm) (hB : B.IsSymm) (hsim : IsSimilar A B) :
    ∃ Q ∈ Matrix.orthogonalGroup ι K, A = Q * B * Qᵀ := by
  -- Step 1: From `S * B * S⁻¹ = A` with `A, B` symmetric, deduce `M := Sᵀ * S` commutes with `B`.
  obtain ⟨S, hSB⟩ := hsim.symm
  let ST : (Matrix ι ι K)ˣ :=
    ⟨S.valᵀ, S.invᵀ, by rw [← transpose_mul, S.inv_val, transpose_one],
      by rw [← transpose_mul, S.val_inv, transpose_one]⟩
  let M : Matrix ι ι K := S.valᵀ * S.val
  have hM_symm : M.IsSymm := Matrix.isSymm_transpose_mul_self S.val
  have hM_unit : IsUnit M := (ST * S).isUnit
  have hAT : S.invᵀ * B * S.valᵀ = S.val * B * S.inv := by
    calc
      S.invᵀ * B * S.valᵀ = S.invᵀ * Bᵀ * S.valᵀ := by rw [hB.eq]
      _ = (S.val * B * S.inv)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Aᵀ := by rw [hSB]
      _ = S.val * B * S.inv := by rw [hA.eq, hSB]
  have hMB_comm : Commute M B := by
    change (S.valᵀ * S.val) * B = B * (S.valᵀ * S.val)
    calc
      (S.valᵀ * S.val) * B = S.valᵀ * (S.val * B * S.inv) * S.val := by
        simp only [Matrix.mul_assoc, S.inv_val, mul_one]
      _ = S.valᵀ * (S.invᵀ * B * S.valᵀ) * S.val := by rw [← hAT]
      _ = (S.valᵀ * S.invᵀ) * B * (S.valᵀ * S.val) := by simp only [Matrix.mul_assoc]
      _ = B * (S.valᵀ * S.val) := by
        rw [show S.valᵀ * S.invᵀ = 1 from ST.val_inv, one_mul]
  -- Step 2: Construct a symmetric polynomial square root `R = q(M)` with `R^2 = M` and `R B = B R`.
  obtain ⟨q, hq⟩ := exists_aeval_sq_eq_of_isUnit hM_unit
  let R : Matrix ι ι K := Polynomial.aeval M q
  have hR_sq : R * R = M := by rwa [← sq]
  have hR_symm : R.IsSymm := hM_symm.aeval q
  have hRB : R * B = B * R := (commute_aeval_left hMB_comm q).eq
  have hR_unit : IsUnit R := isUnit_of_mul_isUnit_left (hR_sq ▸ hM_unit)
  obtain ⟨Ru, hRu⟩ := hR_unit
  let Rinv : Matrix ι ι K := (Ru⁻¹ : (Matrix ι ι K)ˣ)
  have hRRinv : R * Rinv = 1 := hRu ▸ Units.mul_inv Ru
  have hRinvR : Rinv * R = 1 := hRu ▸ Units.inv_mul Ru
  have hRinv_symm : Rinvᵀ = Rinv := by
    have h1 : Rinvᵀ * R = 1 := by
      calc Rinvᵀ * R = (R * Rinv)ᵀ := by rw [transpose_mul, hR_symm.eq]
        _ = 1 := by rw [hRRinv, transpose_one]
    calc Rinvᵀ = Rinvᵀ * 1 := (mul_one Rinvᵀ).symm
      _ = Rinvᵀ * (R * Rinv) := by rw [← hRRinv]
      _ = (Rinvᵀ * R) * Rinv := (Matrix.mul_assoc _ _ _).symm
      _ = Rinv := by rw [h1, one_mul]
  have hRinv_B : Rinv * B = B * Rinv := by
    calc Rinv * B = Rinv * B * (R * Rinv) := by rw [hRRinv, mul_one]
      _ = Rinv * (B * R) * Rinv := by simp only [Matrix.mul_assoc]
      _ = (Rinv * R) * B * Rinv := by rw [← hRB]; simp only [Matrix.mul_assoc]
      _ = B * Rinv := by rw [hRinvR, one_mul]
  -- Step 3: Set `Q := S * R⁻¹`; then `Qᵀ * Q = 1` and `Q * B * Qᵀ = A`.
  let Q : Matrix ι ι K := S.val * Rinv
  have hQ_orth' : Qᵀ * Q = 1 := by
    dsimp only [Q]; rw [transpose_mul, hRinv_symm]
    calc Rinv * S.valᵀ * (S.val * Rinv) = Rinv * M * Rinv := by simp only [M, Matrix.mul_assoc]
      _ = (Rinv * R) * (R * Rinv) := by rw [← hR_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRinvR, hRRinv, mul_one]
  have hQ_mem : Q ∈ Matrix.orthogonalGroup ι K :=
    (Matrix.mem_orthogonalGroup_iff' ι K).mpr hQ_orth'
  have hQT : Qᵀ = R * S.inv := by
    have hright : Q * (R * S.inv) = 1 := by
      calc S.val * Rinv * (R * S.inv) = S.val * (Rinv * R) * S.inv := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRinvR, mul_one, S.val_inv]
    calc Qᵀ = Qᵀ * (Q * (R * S.inv)) := by rw [hright, mul_one]
      _ = (Qᵀ * Q) * (R * S.inv) := by simp only [Matrix.mul_assoc]
      _ = R * S.inv := by rw [hQ_orth', one_mul]
  refine ⟨Q, hQ_mem, ?_⟩
  rw [hQT]; dsimp only [Q]
  calc A = S.val * B * S.inv := hSB.symm
    _ = S.val * B * (Rinv * R) * S.inv := by rw [hRinvR, mul_one]
    _ = S.val * (B * Rinv) * R * S.inv := by simp only [Matrix.mul_assoc]
    _ = S.val * Rinv * B * (R * S.inv) := by rw [← hRinv_B]; simp only [Matrix.mul_assoc]

/-- Over an algebraically closed field of characteristic not `2`, two symmetric matrices are similar
if and only if they are orthogonally similar. -/
theorem IsSymm.isSimilar_iff_exists_orthogonalGroup_conj {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [IsAlgClosed K] [NeZero (2 : K)] {A B : Matrix ι ι K}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    IsSimilar A B ↔ ∃ Q ∈ Matrix.orthogonalGroup ι K, A = Q * B * Qᵀ :=
  ⟨hA.exists_orthogonalGroup_conj_of_isSimilar hB, fun ⟨_, hQ, hAQ⟩ ↦
    hAQ ▸ isSimilar_of_mem_orthogonalGroup_conj hQ⟩

end PolynomialSquareRoot

/-! ### 5. Gantmacher canonical form and distinct-eigenvalue orthogonal diagonalization -/

section CanonicalForm

/-- **Gantmacher canonical form for complex symmetric matrices.** Every `n × n` complex symmetric
matrix `A` is complex orthogonally conjugate (`Q ∈ Matrix.orthogonalGroup (Fin n) ℂ`) to a
block-diagonal sum of symmetric Gantmacher blocks `Matrix.gantmacherBlock (r j) (μ j)` with positive
block sizes summing to `n`, and `A.charpoly = ∏ j, (X - C (μ j)) ^ r j`. -/
theorem IsSymm.exists_orthogonalGroup_gantmacherCanonicalForm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (hsum : ∑ j, r j = n) (μ : Fin p → ℂ)
      (Q : Matrix.orthogonalGroup (Fin n) ℂ),
      (∀ j, 0 < r j) ∧
        A = (Q : Matrix (Fin n) (Fin n) ℂ) *
            sigmaBlockDiag r hsum (fun j ↦ gantmacherBlock (r j) (μ j)) *
            (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ ∧
        A.charpoly = ∏ j, (Polynomial.X - Polynomial.C (μ j)) ^ r j := by
  obtain ⟨p, r, μ, hsum, hr, hAJ⟩ := exists_isSimilar_jordanNormalMatrix A
  let G : Matrix (Fin n) (Fin n) ℂ :=
    sigmaBlockDiag r hsum (fun j ↦ gantmacherBlock (r j) (μ j))
  have hG_symm : G.IsSymm :=
    isSymm_sigmaBlockDiag r hsum fun j ↦ isSymm_gantmacherBlock (r j) (μ j)
  have hGJ : IsSimilar G (jordanNormalMatrix r μ hsum) := by
    rw [jordanNormalMatrix_def]
    exact isSimilar_sigmaBlockDiag r hsum fun j ↦
      isSimilar_gantmacherBlock_upperJordanBlock (r j) (μ j)
  have hAG : IsSimilar A G := hAJ.trans hGJ.symm
  obtain ⟨Q, hQ, hAQ⟩ := hA.exists_orthogonalGroup_conj_of_isSimilar hG_symm hAG
  refine ⟨p, r, hsum, μ, ⟨Q, hQ⟩, hr, hAQ, ?_⟩
  rw [hAG.charpoly_eq]
  dsimp only [G]
  rw [charpoly_sigmaBlockDiag]
  exact Finset.prod_congr rfl fun j _ ↦ charpoly_gantmacherBlock (r j) (μ j)

/-- Over an algebraically closed field of characteristic not `2`, any symmetric matrix that is
similar to `Matrix.diagonal d` (even with repeated diagonal entries) is orthogonally conjugate to
`Matrix.diagonal d`. -/
theorem IsSymm.exists_orthogonalGroup_diagonal_of_isSimilar_diagonal {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] [IsAlgClosed K] [NeZero (2 : K)] {A : Matrix ι ι K}
    (hA : A.IsSymm) {d : ι → K} (hsim : IsSimilar A (Matrix.diagonal d)) :
    ∃ Q ∈ Matrix.orthogonalGroup ι K, A = Q * Matrix.diagonal d * Qᵀ :=
  hA.exists_orthogonalGroup_conj_of_isSimilar (Matrix.isSymm_diagonal d) hsim

/-- If `∏ j, (X - C (μ j)) ^ r j` is separable over a nontrivial commutative ring and all exponents
`r j` are positive, then every block size `r j` equals `1` and `μ` is injective. -/
theorem gantmacherCanonicalForm_block_size_eq_one_of_separable {p : ℕ} {R : Type*}
    [CommRing R] [Nontrivial R] {r : Fin p → ℕ} {μ : Fin p → R} (hr : ∀ j, 0 < r j)
    (hsep : (∏ j, (Polynomial.X - Polynomial.C (μ j)) ^ r j).Separable) :
    (∀ j, r j = 1) ∧ Function.Injective μ := by
  have hr1 : ∀ j, r j = 1 := by
    intro j
    have hpos := hr j
    by_contra hne
    have h2 : 2 ≤ r j := by omega
    have hdvd_pow : (Polynomial.X - Polynomial.C (μ j)) ^ 2 ∣
        (Polynomial.X - Polynomial.C (μ j)) ^ r j := pow_dvd_pow _ h2
    have hdvd_prod : (Polynomial.X - Polynomial.C (μ j)) ^ r j ∣
        ∏ k, (Polynomial.X - Polynomial.C (μ k)) ^ r k :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hmul_dvd : (Polynomial.X - Polynomial.C (μ j)) * (Polynomial.X - Polynomial.C (μ j)) ∣
        ∏ k, (Polynomial.X - Polynomial.C (μ k)) ^ r k := by
      rw [← sq]
      exact hdvd_pow.trans hdvd_prod
    exact Polynomial.not_isUnit_X_sub_C (μ j)
      (Polynomial.isUnit_of_self_mul_dvd_separable hsep hmul_dvd)
  refine ⟨hr1, ?_⟩
  have hprod : (∏ j, (Polynomial.X - Polynomial.C (μ j)) ^ r j) =
      ∏ j, (Polynomial.X - Polynomial.C (μ j)) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [hr1 j, pow_one]
  rw [hprod] at hsep
  exact hsep.injective_of_prod_X_sub_C

private theorem gantmacherBlock_apply_of_eq_one {k : ℕ} (hk : k = 1) (μ : ℂ) (i j : Fin k) :
    gantmacherBlock k μ i j = μ := by
  subst hk; fin_cases i; fin_cases j; simp

/-- When every block size `r j` equals `1`, the block-diagonal Gantmacher matrix collapses to
`Matrix.diagonal (μ ∘ finCongr hp.symm)` because every `1 × 1` Gantmacher nilpotent block
vanishes. -/
theorem sigmaBlockDiag_gantmacherBlock_eq_diagonal_of_eq_one {p n : ℕ}
    {r : Fin p → ℕ} (hsum : ∑ j, r j = n) (μ : Fin p → ℂ) (hr1 : ∀ j, r j = 1) :
    let hp : p = n := by simpa [hr1] using hsum
    sigmaBlockDiag r hsum (fun j ↦ gantmacherBlock (r j) (μ j)) =
      Matrix.diagonal (fun i : Fin n ↦ μ (finCongr hp.symm i)) := by
  intro hp
  have hcast (a : Fin n) :
      Fin.cast hsum (finSigmaFinEquiv
        ⟨finCongr hp.symm a, ⟨0, by rw [hr1]; exact Nat.one_pos⟩⟩) = a := by
    apply Fin.ext
    rw [Fin.val_cast, finSigmaFinEquiv_apply]
    simp only [hr1, Finset.sum_const, smul_eq_mul, mul_one, add_zero]
    rw [Finset.card_univ, Fintype.card_fin, finCongr_apply_coe]
  ext a b
  conv_lhs => rw [← hcast a, ← hcast b]
  by_cases hab : a = b
  · subst hab
    rw [sigmaBlockDiag_apply_same, Matrix.diagonal_apply_eq]
    exact gantmacherBlock_apply_of_eq_one (hr1 _) _ _ _
  · have hne : finCongr hp.symm a ≠ finCongr hp.symm b :=
      fun h ↦ hab ((finCongr hp.symm).injective h)
    rw [sigmaBlockDiag_apply_ne r hsum _ hne, Matrix.diagonal_apply_ne _ hab]

/-- Over a field `K`, the characteristic polynomial of `Matrix.diagonal d` is separable if and only
if `d` is injective. -/
theorem separable_charpoly_diagonal_iff {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (d : ι → K) :
    (Matrix.diagonal d).charpoly.Separable ↔ Function.Injective d := by
  rw [Matrix.charpoly_diagonal]
  refine ⟨Polynomial.Separable.injective_of_prod_X_sub_C, fun hinj ↦ ?_⟩
  refine Polynomial.separable_prod' ?_ (fun _ _ ↦ Polynomial.separable_X_sub_C)
  intro i _ j _ hij
  have hsub : d j - d i ≠ 0 := sub_ne_zero.mpr (hinj.ne hij.symm)
  refine ⟨Polynomial.C (d j - d i)⁻¹, -(Polynomial.C (d j - d i)⁻¹), ?_⟩
  have hcalc : Polynomial.C (d j - d i)⁻¹ * (Polynomial.X - Polynomial.C (d i)) +
      -(Polynomial.C (d j - d i)⁻¹) * (Polynomial.X - Polynomial.C (d j)) =
      Polynomial.C (d j - d i)⁻¹ * (Polynomial.C (d j) - Polynomial.C (d i)) := by ring
  rw [hcalc, ← map_sub, ← map_mul, inv_mul_cancel₀ hsub, map_one]

/-- **Complex orthogonal diagonalization of symmetric matrices with simple spectrum.** If an
`n × n` complex symmetric matrix `A` has separable characteristic polynomial (`n` distinct
eigenvalues), then in its Gantmacher canonical form every nilpotent block `S_j` vanishes and there
exist `Q ∈ Matrix.orthogonalGroup (Fin n) ℂ` and an injective tuple `d : Fin n → ℂ` such that
`A = Q * Matrix.diagonal d * Qᵀ`. -/
theorem IsSymm.exists_orthogonalGroup_diagonal_of_separable_charpoly {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) (hsep : A.charpoly.Separable) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℂ, ∃ d : Fin n → ℂ,
      Function.Injective d ∧ A = Q * Matrix.diagonal d * Qᵀ := by
  obtain ⟨p, r, hsum, μ, Q, hr, hAQ, hcp⟩ := hA.exists_orthogonalGroup_gantmacherCanonicalForm
  rw [hcp] at hsep
  obtain ⟨hr1, hμ_inj⟩ := gantmacherCanonicalForm_block_size_eq_one_of_separable hr hsep
  have hp : p = n := by simpa [hr1] using hsum
  have hdiag := sigmaBlockDiag_gantmacherBlock_eq_diagonal_of_eq_one hsum μ hr1
  exact ⟨(Q : Matrix (Fin n) (Fin n) ℂ), Q.property, fun i ↦ μ (finCongr hp.symm i),
    hμ_inj.comp (finCongr hp.symm).injective, by rw [hAQ, hdiag]⟩

end CanonicalForm

/-! ### 6. Sharpness and non-vacuity witnesses -/

section Witnesses

/-- The `2 × 2` complex symmetric nilpotent Gantmacher block `Matrix.gantmacherNilpotentBlock 2` is
nonzero (its `(0, 1)` entry equals `2⁻¹`). -/
theorem gantmacherNilpotentBlock_two_ne_zero : gantmacherNilpotentBlock 2 ≠ 0 := by
  intro h0
  have h01 := congrFun (congrFun h0 0) 1
  rw [gantmacherNilpotentBlock_apply, Matrix.zero_apply] at h01
  norm_num [Fin.rev] at h01

/-- `Matrix.gantmacherNilpotentBlock 2` is not similar to any complex diagonal matrix. -/
theorem not_exists_isSimilar_diagonal_gantmacherNilpotentBlock_two :
    ¬ ∃ d : Fin 2 → ℂ, IsSimilar (gantmacherNilpotentBlock 2) (Matrix.diagonal d) := by
  rintro ⟨d, hsim⟩
  have hsq : IsSimilar ((Matrix.diagonal d) ^ 2) 0 := by
    have hpow := hsim.symm.pow 2; rwa [gantmacherNilpotentBlock_pow_self] at hpow
  have hdiag_sq : (Matrix.diagonal d) ^ 2 = 0 := hsq.eq_zero_of_isSimilar_zero
  have hd0 : Matrix.diagonal d = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hi := congrFun (congrFun hdiag_sq i) i
      rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply] at hi
      rw [Matrix.diagonal_apply_eq, Matrix.zero_apply]
      exact eq_zero_of_pow_eq_zero hi
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.zero_apply]
  exact gantmacherNilpotentBlock_two_ne_zero (hd0 ▸ hsim).eq_zero_of_isSimilar_zero

/-- **Failure of complex orthogonal diagonalizability without distinct eigenvalues.** Although
`Matrix.gantmacherNilpotentBlock 2` is complex symmetric and nilpotent of index `2`, there exist no
`Q : Matrix.orthogonalGroup (Fin 2) ℂ` and `d : Fin 2 → ℂ` with
`gantmacherNilpotentBlock 2 = Q * Matrix.diagonal d * Qᵀ`. -/
theorem not_exists_orthogonalGroup_diagonal_gantmacherNilpotentBlock_two :
    ¬ ∃ (Q : Matrix.orthogonalGroup (Fin 2) ℂ) (d : Fin 2 → ℂ),
      gantmacherNilpotentBlock 2 =
        (Q : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal d *
          (Q : Matrix (Fin 2) (Fin 2) ℂ)ᵀ := by
  rintro ⟨Q, d, hQd⟩
  exact not_exists_isSimilar_diagonal_gantmacherNilpotentBlock_two
    ⟨d, hQd ▸ isSimilar_of_mem_orthogonalGroup_conj Q.property⟩

/-- Non-vacuity witness: the non-diagonal `2 × 2` complex symmetric matrix
`PaperLib.Matrix.reversal 2 ℂ` has separable characteristic polynomial `X ^ 2 - 1` and is complex
orthogonally diagonalizable with distinct eigenvalues. -/
theorem exists_orthogonalGroup_diagonal_reversal_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := reversal 2 ℂ
    A.IsSymm ∧ ¬ A.IsDiag ∧ A.charpoly.Separable ∧
      ∃ Q ∈ Matrix.orthogonalGroup (Fin 2) ℂ, ∃ d : Fin 2 → ℂ,
        Function.Injective d ∧ A = Q * Matrix.diagonal d * Qᵀ := by
  intro A
  have hsymm : A.IsSymm := reversal_isSymm 2
  have hnot_diag : ¬ A.IsDiag := fun hdiag ↦ by
    have h01 : A 0 1 = 0 := hdiag (by decide)
    dsimp only [A] at h01; rw [reversal_apply] at h01; simp [Fin.rev] at h01
  have hcp : A.charpoly = Polynomial.X ^ 2 - 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    have h00 : A.charmatrix 0 0 = Polynomial.X := by simp [A, Matrix.charmatrix, Fin.rev]
    have h01 : A.charmatrix 0 1 = -1 := by simp [A, Matrix.charmatrix, Fin.rev]
    have h10 : A.charmatrix 1 0 = -1 := by simp [A, Matrix.charmatrix, Fin.rev]
    have h11 : A.charmatrix 1 1 = Polynomial.X := by simp [A, Matrix.charmatrix, Fin.rev]
    rw [h00, h01, h10, h11]; ring
  have hsep : A.charpoly.Separable := by
    rw [hcp, show (Polynomial.X ^ 2 - 1 : ℂ[X]) = Polynomial.X ^ 2 - Polynomial.C ((1 : ℂˣ) : ℂ) by
      simp]
    exact Polynomial.separable_X_pow_sub_C_unit 1 (isUnit_iff_ne_zero.mpr (by norm_num))
  exact ⟨hsymm, hnot_diag, hsep, hsymm.exists_orthogonalGroup_diagonal_of_separable_charpoly hsep⟩

end Witnesses

end Matrix
