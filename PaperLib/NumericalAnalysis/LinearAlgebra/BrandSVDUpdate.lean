module

public import PaperLib.NumericalAnalysis.LinearAlgebra.IncrementalSVD
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.LinearAlgebra.TensorProduct.Rank
import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Brand's Incremental Singular Value Decomposition Update

This module formalizes Brand's algebraic and numerical rank-`n` update for real compact singular
value decompositions `X + A * Bᵀ` inside `namespace Matrix`, built on top of
`Matrix.CompactSVD` (`PaperLib.Analysis.Matrix.CompactSVD`), block concatenation and
orthogonal-complement APIs (`Matrix.colAppend`, `Matrix.diagAppend`, `Matrix.orthComplCols`,
`Matrix.IsOrthonormalCols.colAppend`) from
`PaperLib.NumericalAnalysis.LinearAlgebra.IncrementalSVD`, and thin QR / orthogonal-complement
APIs from `PaperLib.NumericalAnalysis.LinearAlgebra.Householder`,
`PaperLib.LinearAlgebra.TensorProduct.Rank`, and
`PaperLib.Analysis.Matrix.SingularSubspacePerturbation`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Matrix.orthComplCols_eq_one_sub_mul`: bridges `Matrix.orthComplCols U A` from
  `IncrementalSVD` to `(1 - U * Uᵀ) * A`.
* `Matrix.exists_orth_compl_thin_qr`: existence of an orthonormal QR factorization
  `(1 - U * Uᵀ) * A = Q_A * R_A` with `Uᵀ * Q_A = 0` and nonnegative upper-triangular diagonal on
  `R_A` whenever `r + n ≤ m` (reusing `Matrix.isUnitaryCols_real_iff_isOrthonormalCols` from
  `PaperLib.LinearAlgebra.TensorProduct.Rank`; complementary to the rank-adaptive
  unconditional `Matrix.exists_orthComplCols_factor` in `IncrementalSVD`).
* `Matrix.brandUpperFactor`, `Matrix.brandUpperFactor_def`,
  `Matrix.brandUpperFactor_apply_castAdd_castAdd`, `Matrix.brandUpperFactor_apply_castAdd_natAdd`,
  `Matrix.brandUpperFactor_apply_natAdd_castAdd`, `Matrix.brandUpperFactor_apply_natAdd_natAdd`,
  `Matrix.colAppend_mul_brandUpperFactor`, `Matrix.brandMiddleMatrix`,
  `Matrix.brandMiddleMatrix_def`: Brand upper-triangular block factor
  `K_A = [[1, Uᵀ * A], [0, R_A]]` and `(r + n) × (r + n)` middle update matrix
  `M_S = K_A * diagAppend (diagonal D) 1 * K_Bᵀ`.
* `Matrix.brand_add_mul_transpose_eq`, `Matrix.brand_compactSVD_update`,
  `Matrix.exists_brand_svd_update`: exact Brand rank-`n` decomposition identity, updated
  `CompactSVD` construction, and constructive existence of an ordered rank-`(r + n)` compact SVD
  of `X + A * Bᵀ` using `Matrix.colAppend`.
* `Matrix.symmetric_brandMiddleMatrix_isSymm`, `Matrix.symmetric_brandMiddleMatrix_posSemidef`:
  symmetry and positive semidefiniteness of `brandMiddleMatrix` under symmetric PSD updates.

## References

* Constantin Octavian Puiu, *Brand New K-FACs: Speeding up K-FAC with Online Decomposition
  Updates*, arXiv:2210.08494 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Orthogonal Complement Thin QR Factorization and Bridge to `Matrix.orthComplCols` -/

section OrthComplQR

/-- Equivalence between `Matrix.orthComplCols U A = A - U * (Uᵀ * A)` and the projection product
`(1 - U * Uᵀ) * A`. -/
theorem orthComplCols_eq_one_sub_mul {m r n : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    orthComplCols U A = (1 - U * Uᵀ) * A := by
  rw [orthComplCols_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- Existence of a thin QR factorization of `(1 - U * Uᵀ) * A = Matrix.orthComplCols U A`: whenever
`U` has `r` orthonormal columns in `ℝ^m` and `r + n ≤ m`, there exist
`Q_A : Matrix (Fin m) (Fin n) ℝ` and upper-triangular `R_A : Matrix (Fin n) (Fin n) ℝ` with
nonnegative diagonal such that `Q_A` has orthonormal columns orthogonal to `U` and
`(1 - U * Uᵀ) * A = Q_A * R_A`. Unlike `Matrix.exists_orthComplCols_factor` (which adapts inner
dimension `q ≤ n` without `r + n ≤ m`), this theorem keeps fixed width `n` and upper-triangular
`R_A`. -/
theorem exists_orth_compl_thin_qr {m r n : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (A : Matrix (Fin m) (Fin n) ℝ) (hrn : r + n ≤ m) :
    ∃ (Q_A : Matrix (Fin m) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ),
      Q_A.IsOrthonormalCols ∧ Uᵀ * Q_A = 0 ∧ R_A.IsUpperTriangular ∧
        (∀ j, 0 ≤ R_A j j) ∧ (1 - U * Uᵀ) * A = Q_A * R_A := by
  obtain ⟨U_perp, hUp_orth, hUUp, hsum⟩ := Matrix.exists_isOrthonormalCols_compl hU
  have hnmr : n ≤ m - r := by omega
  obtain ⟨Q_tilde, R_A, hQt_unit, hRA_tri, hRA_diag, hQR, -⟩ :=
    Matrix.exists_thin_qr_factorization hnmr (U_perpᵀ * A)
  have hQt_orth : Q_tilde.IsOrthonormalCols :=
    (Matrix.isUnitaryCols_real_iff_isOrthonormalCols Q_tilde).mp hQt_unit
  refine ⟨U_perp * Q_tilde, R_A, hUp_orth.mul hQt_orth, ?_, hRA_tri, hRA_diag, ?_⟩
  · rw [← Matrix.mul_assoc, hUUp, Matrix.zero_mul]
  · have hproj : 1 - U * Uᵀ = U_perp * U_perpᵀ := (eq_sub_of_add_eq' hsum).symm
    rw [hproj, Matrix.mul_assoc, hQR, ← Matrix.mul_assoc]

end OrthComplQR

/-! ### 2. Brand Upper Factor, Middle Matrix, and Rank-`n` SVD Update -/

section BrandUpdate

/-- Brand's block upper-triangular update factor `[[1, Uᵀ * A], [0, R_A]]` reindexed onto
`Fin (r + n) × Fin (r + n)` via `finSumFinEquiv`. -/
def brandUpperFactor {m r n : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (r + n)) (Fin (r + n)) ℝ :=
  (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (Uᵀ * A) 0 R_A).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional expansion of `Matrix.brandUpperFactor`. -/
theorem brandUpperFactor_def {m r n : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ) :
    brandUpperFactor U A R_A =
      (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (Uᵀ * A) 0 R_A).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  rfl

/-- Top-left block entry evaluation for `Matrix.brandUpperFactor`. -/
@[simp, grind =]
theorem brandUpperFactor_apply_castAdd_castAdd {m r n : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin r) :
    brandUpperFactor U A R_A (Fin.castAdd n i) (Fin.castAdd n j) =
      (1 : Matrix (Fin r) (Fin r) ℝ) i j := by
  simp [brandUpperFactor_def]

/-- Top-right block entry evaluation for `Matrix.brandUpperFactor`. -/
@[simp, grind =]
theorem brandUpperFactor_apply_castAdd_natAdd {m r n : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ) (i : Fin r) (j : Fin n) :
    brandUpperFactor U A R_A (Fin.castAdd n i) (Fin.natAdd r j) = (Uᵀ * A) i j := by
  simp [brandUpperFactor_def]

/-- Bottom-left block entry evaluation for `Matrix.brandUpperFactor`. -/
@[simp, grind =]
theorem brandUpperFactor_apply_natAdd_castAdd {m r n : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (j : Fin r) :
    brandUpperFactor U A R_A (Fin.natAdd r i) (Fin.castAdd n j) = 0 := by
  simp [brandUpperFactor_def]

/-- Bottom-right block entry evaluation for `Matrix.brandUpperFactor`. -/
@[simp, grind =]
theorem brandUpperFactor_apply_natAdd_natAdd {m r n : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    brandUpperFactor U A R_A (Fin.natAdd r i) (Fin.natAdd r j) = R_A i j := by
  simp [brandUpperFactor_def]

/-- Orthogonal basis expansion identity `colAppend U Q_A * brandUpperFactor U A R_A = colAppend U A`
whenever `(1 - U * Uᵀ) * A = Q_A * R_A`. -/
theorem colAppend_mul_brandUpperFactor {m r n : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (Q_A A : Matrix (Fin m) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ)
    (hA : (1 - U * Uᵀ) * A = Q_A * R_A) :
    colAppend U Q_A * brandUpperFactor U A R_A = colAppend U A := by
  rw [colAppend_def, colAppend_def, brandUpperFactor_def, Matrix.submatrix_mul_equiv,
    Matrix.fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hcol : U * (Uᵀ * A) + Q_A * R_A = A := by
    rw [← hA, ← orthComplCols_eq_one_sub_mul, orthComplCols_def, add_sub_cancel]
  rw [hcol]

/-- Brand's `(r + n) × (r + n)` middle core matrix
`K_A * diagAppend (diagonal D) 1 * K_Bᵀ` for a rank-`n` update `U * diagonal D * Vᵀ + A * Bᵀ`. -/
def brandMiddleMatrix {m d r n : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin d) (Fin r) ℝ) (D : Fin r → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) (R_A R_B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (r + n)) (Fin (r + n)) ℝ :=
  brandUpperFactor U A R_A *
    diagAppend (Matrix.diagonal D) (1 : Matrix (Fin n) (Fin n) ℝ) *
    (brandUpperFactor V B R_B)ᵀ

/-- Definitional expansion of `Matrix.brandMiddleMatrix`. -/
theorem brandMiddleMatrix_def {m d r n : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin d) (Fin r) ℝ) (D : Fin r → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) (R_A R_B : Matrix (Fin n) (Fin n) ℝ) :
    brandMiddleMatrix U V D A B R_A R_B =
      brandUpperFactor U A R_A *
        diagAppend (Matrix.diagonal D) (1 : Matrix (Fin n) (Fin n) ℝ) *
        (brandUpperFactor V B R_B)ᵀ := by
  rfl

/-- Exact algebraic factorization underlying Brand's rank-`n` update: whenever
`(1 - U * Uᵀ) * A = Q_A * R_A` and `(1 - V * Vᵀ) * B = Q_B * R_B`,
`U * diagonal D * Vᵀ + A * Bᵀ = colAppend U Q_A * brandMiddleMatrix U V D A B R_A R_B *
(colAppend V Q_B)ᵀ`. -/
theorem brand_add_mul_transpose_eq {m d r n : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin d) (Fin r) ℝ)
    (D : Fin r → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ)
    {Q_A : Matrix (Fin m) (Fin n) ℝ} {R_A : Matrix (Fin n) (Fin n) ℝ}
    {Q_B : Matrix (Fin d) (Fin n) ℝ} {R_B : Matrix (Fin n) (Fin n) ℝ}
    (hA : (1 - U * Uᵀ) * A = Q_A * R_A) (hB : (1 - V * Vᵀ) * B = Q_B * R_B) :
    U * Matrix.diagonal D * Vᵀ + A * Bᵀ =
      colAppend U Q_A * brandMiddleMatrix U V D A B R_A R_B * (colAppend V Q_B)ᵀ := by
  have hleft : colAppend U Q_A * brandUpperFactor U A R_A = colAppend U A :=
    colAppend_mul_brandUpperFactor U Q_A A R_A hA
  have hright : (brandUpperFactor V B R_B)ᵀ * (colAppend V Q_B)ᵀ = (colAppend V B)ᵀ := by
    rw [← Matrix.transpose_mul, colAppend_mul_brandUpperFactor V Q_B B R_B hB]
  rw [brandMiddleMatrix_def]
  calc
    U * Matrix.diagonal D * Vᵀ + A * Bᵀ
        = Matrix.fromCols (U * Matrix.diagonal D) A * (Matrix.fromCols V B)ᵀ := by
          rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    _ = colAppend (U * Matrix.diagonal D) A * (colAppend V B)ᵀ := by
          rw [colAppend_def, colAppend_def, Matrix.transpose_submatrix,
            Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    _ = colAppend U A * diagAppend (Matrix.diagonal D) (1 : Matrix (Fin n) (Fin n) ℝ) *
          (colAppend V B)ᵀ := by
          rw [colAppend_mul_diagAppend, Matrix.mul_one]
    _ = colAppend U Q_A *
          (brandUpperFactor U A R_A *
            diagAppend (Matrix.diagonal D) (1 : Matrix (Fin n) (Fin n) ℝ) *
            (brandUpperFactor V B R_B)ᵀ) *
          (colAppend V Q_B)ᵀ := by
          rw [← hleft, ← hright]
          simp only [Matrix.mul_assoc]

/-- Given a compact SVD `D_X` of `X`, orthonormal orthogonal-complement QR factors `(Q_A, R_A)` of
`A` and `(Q_B, R_B)` of `B`, and any compact SVD `D_M` of `brandMiddleMatrix`, the updated
factorization `⟨colAppend D_X.U Q_A * D_M.U, D_M.s, colAppend D_X.V Q_B * D_M.V⟩` is a compact
SVD of `X + A * Bᵀ`. -/
theorem brand_compactSVD_update {m d r n k : ℕ}
    {D_X : CompactSVD m d r} {X : Matrix (Fin m) (Fin d) ℝ} (hX : D_X.IsCompactSVD X)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    {Q_A : Matrix (Fin m) (Fin n) ℝ} {R_A : Matrix (Fin n) (Fin n) ℝ}
    (hQA_orth : Q_A.IsOrthonormalCols) (hUQA : D_X.Uᵀ * Q_A = 0)
    (hA : (1 - D_X.U * D_X.Uᵀ) * A = Q_A * R_A)
    {Q_B : Matrix (Fin d) (Fin n) ℝ} {R_B : Matrix (Fin n) (Fin n) ℝ}
    (hQB_orth : Q_B.IsOrthonormalCols) (hVQB : D_X.Vᵀ * Q_B = 0)
    (hB : (1 - D_X.V * D_X.Vᵀ) * B = Q_B * R_B)
    {D_M : CompactSVD (r + n) (r + n) k}
    (hM : D_M.IsCompactSVD (brandMiddleMatrix D_X.U D_X.V D_X.s A B R_A R_B)) :
    (⟨colAppend D_X.U Q_A * D_M.U, D_M.s, colAppend D_X.V Q_B * D_M.V⟩ :
      CompactSVD m d k).IsCompactSVD (X + A * Bᵀ) := by
  rcases hX with ⟨hU, hV, -, hXeq⟩
  rcases hM with ⟨hMU, hMV, hMs, hMeq⟩
  refine ⟨(hU.colAppend hQA_orth hUQA).mul hMU, (hV.colAppend hQB_orth hVQB).mul hMV, hMs, ?_⟩
  rw [CompactSVD.eval_def, hXeq, CompactSVD.eval_def,
    brand_add_mul_transpose_eq D_X.U D_X.V D_X.s A B hA hB, hMeq, CompactSVD.eval_def]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Constructive existence of an updated compact SVD of inner rank `r + n` with nonincreasing
singular values for `X + A * Bᵀ`, whenever `r + n ≤ m` and `r + n ≤ d`, obtained via
`exists_orth_compl_thin_qr` and `canonicalThinSVD` of `brandMiddleMatrix`. -/
theorem exists_brand_svd_update {m d r n : ℕ}
    {D_X : CompactSVD m d r} {X : Matrix (Fin m) (Fin d) ℝ} (hX : D_X.IsCompactSVD X)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ)
    (hrm : r + n ≤ m) (hrd : r + n ≤ d) :
    ∃ D_hat : CompactSVD m d (r + n),
      D_hat.IsCompactSVD (X + A * Bᵀ) ∧ Antitone D_hat.s := by
  have hU : D_X.U.IsOrthonormalCols := hX.1
  have hV : D_X.V.IsOrthonormalCols := hX.2.1
  obtain ⟨Q_A, R_A, hQA_orth, hUQA, -, -, hA⟩ := exists_orth_compl_thin_qr hU A hrm
  obtain ⟨Q_B, R_B, hQB_orth, hVQB, -, -, hB⟩ := exists_orth_compl_thin_qr hV B hrd
  let M : Matrix (Fin (r + n)) (Fin (r + n)) ℝ :=
    brandMiddleMatrix D_X.U D_X.V D_X.s A B R_A R_B
  let D_M0 : CompactSVD (r + n) (r + n) (min (r + n) (r + n)) := canonicalThinSVD M
  have hM0 : D_M0.IsOrderedThinSVD M := isOrderedThinSVD_canonicalThinSVD M
  let D_M : CompactSVD (r + n) (r + n) (r + n) := D_M0.castRank (Nat.min_self (r + n))
  have hM : D_M.IsCompactSVD M := hM0.1.castRank (Nat.min_self (r + n))
  have hanti : Antitone D_M.s := fun i j hij ↦
    hM0.2 (show Fin.cast (Nat.min_self (r + n)).symm i ≤
      Fin.cast (Nat.min_self (r + n)).symm j from hij)
  exact ⟨⟨colAppend D_X.U Q_A * D_M.U, D_M.s, colAppend D_X.V Q_B * D_M.V⟩,
    brand_compactSVD_update hX hQA_orth hUQA hA hQB_orth hVQB hB hM, hanti⟩

end BrandUpdate

/-! ### 3. Symmetry and Positive Semidefiniteness of Symmetric Updates -/

section SymmetricPSD

/-- When `V = U`, `B = A`, and `R_B = R_A`, Brand's middle matrix
`brandMiddleMatrix U U D A A R_A R_A` is symmetric. -/
theorem symmetric_brandMiddleMatrix_isSymm {m r n : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (D : Fin r → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ) :
    (brandMiddleMatrix U U D A A R_A R_A).IsSymm := by
  let S := diagAppend (Matrix.diagonal D) (1 : Matrix (Fin n) (Fin n) ℝ)
  have hS : Sᵀ = S := by
    simp only [S, diagAppend_transpose, Matrix.diagonal_transpose, Matrix.transpose_one]
  rw [Matrix.IsSymm, brandMiddleMatrix_def]
  change (brandUpperFactor U A R_A * S * (brandUpperFactor U A R_A)ᵀ)ᵀ =
    brandUpperFactor U A R_A * S * (brandUpperFactor U A R_A)ᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS, Matrix.mul_assoc]

/-- When `V = U`, `B = A`, `R_B = R_A`, and `∀ i, 0 ≤ D i`, Brand's middle matrix
`brandMiddleMatrix U U D A A R_A R_A` is positive semidefinite. -/
theorem symmetric_brandMiddleMatrix_posSemidef {m r n : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (D : Fin r → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i, 0 ≤ D i) :
    (brandMiddleMatrix U U D A A R_A R_A).PosSemidef := by
  let S0 : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal D) 0 0 (1 : Matrix (Fin n) (Fin n) ℝ)
  have hS0_psd : S0.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [S0, Matrix.fromBlocks_transpose, Matrix.diagonal_transpose, Matrix.transpose_zero,
        Matrix.transpose_one]
    · simp only [S0, star_trivial, Matrix.fromBlocks_mulVec]
      rw [Matrix.dotProduct_block]
      simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero,
        zero_add, Matrix.one_mulVec, Matrix.mulVec_diagonal, dotProduct]
      refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_)
        (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
      simpa only [mul_left_comm] using mul_nonneg (hD i) (mul_self_nonneg (x (Sum.inl i)))
  have hS_psd : (diagAppend (Matrix.diagonal D) (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [diagAppend_def]
    exact hS0_psd.submatrix finSumFinEquiv.symm
  rw [brandMiddleMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS_psd.mul_mul_conjTranspose_same (brandUpperFactor U A R_A)

end SymmetricPSD

end Matrix
