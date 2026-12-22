module

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import PaperLib.Optimization.Complementarity.PositivelyBounded
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Diagonal Scaling, Lyapunov Stability, and Singular-Value Bridges for P- and M-Matrices

This module develops diagonal-scaling positivity, Lyapunov diagonal stability, and Euclidean
singular-value nonsingularity criteria for real P-matrices and nonsingular M-matrices:

1. **Diagonal convex-combination determinant positivity for P-matrices**: for any P-matrix `A`
   over a linearly ordered field `R` and weights `d i ∈ Set.Icc (0 : R) 1`, the convex combination
   `diagonal d + A * diagonal (fun i ↦ 1 - d i)` has strictly positive determinant
   (`Matrix.IsPMatrix.det_diagonal_add_mul_one_sub_diagonal_pos`), together with positive-scalar
   versions (`Matrix.IsPMatrix.det_diagonal_add_smul_mul_one_sub_diagonal_pos`), the complementary
   convention `diagonal (fun i ↦ 1 - s i) + (t • A) * diagonal s`
   (`Matrix.IsPMatrix.det_one_sub_diagonal_add_smul_mul_diagonal_pos`), unit invertibility, and
   bijectivity on `EuclideanSpace ℝ ι` (both as `LinearMap` and `ContinuousLinearMap`).
2. **Nonsingular M-matrix Lyapunov diagonal stability and P-matrix quadratic criteria**: every
   real nonsingular M-matrix (equivalently, every Z-matrix that is a P-matrix) admits a positive
   diagonal scaling `d` such that `diagonal d * A + Aᵀ * diagonal d` is positive definite
   (`Matrix.IsZMatrix.exists_pos_diag_posDef_add_transpose_of_isPMatrix`,
   `Matrix.IsNonsingularMMatrix.exists_pos_diag_posDef_add_transpose`) and hence satisfies a
   uniform quadratic coercivity bound `c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ ((diagonal d * A) *ᵥ x)`
   (`Matrix.IsNonsingularMMatrix.exists_pos_diag_quadForm_ge`). Conversely, pointwise positive
   diagonal quadratic positivity characterizes all real P-matrices
   (`Matrix.isPMatrix_of_forall_ne_zero_exists_pos_diag_quadForm_pos`,
   `Matrix.isPMatrix_iff_forall_ne_zero_exists_pos_diag_quadForm_pos`).
3. **Gram nonsingularity and Euclidean singular-value bridges**: nonsingularity `A.det ≠ 0` of a
   real square matrix is equivalent to positive definiteness of `A * Aᵀ` or `Aᵀ * A`
   (`Matrix.det_ne_zero_iff_mul_transpose_posDef`, `Matrix.det_ne_zero_iff_transpose_mul_posDef`)
   and to strict positivity of all `Fintype.card ι` Euclidean singular values
   (`Matrix.det_ne_zero_iff_forall_singularValues_pos`,
   `Matrix.det_ne_zero_of_forall_singularValues_pos`), accompanied by unit singular-vector pairs
   (`Matrix.exists_unit_singularVecPair_of_singularValues`) and coercivity lower bounds on all
   singular values (`Matrix.le_singularValues_of_mul_norm_le`).
4. **Nontrivial `Fin 2` witnesses**: concrete non-symmetric `2 × 2` witnesses for diagonal convex
   combinations, Lyapunov diagonal stability (showing non-uniform scaling is necessary since
   `A + Aᵀ` fails positive definiteness), and sharpness of `Matrix.IsPMatrix` for diagonal convex
   combinations.

## Main declarations

- `Matrix.IsPMatrix.det_diagonal_add_mul_one_sub_diagonal_pos`,
  `Matrix.IsPMatrix.det_diagonal_add_smul_mul_one_sub_diagonal_pos`,
  `Matrix.IsPMatrix.det_one_sub_diagonal_add_smul_mul_diagonal_pos`,
  `Matrix.IsPMatrix.isUnit_diagonal_add_smul_mul_one_sub_diagonal`,
  `Matrix.IsPMatrix.isUnit_one_sub_diagonal_add_smul_mul_diagonal`,
  `Matrix.IsPMatrix.bijective_toEuclideanLin_diagonal_add_smul_mul_one_sub_diagonal`,
  `Matrix.IsPMatrix.bijective_toContinuousLinearMap_diagonal_add_smul_mul_one_sub_diagonal`,
  `Matrix.IsPMatrix.bijective_toEuclideanLin_one_sub_diagonal_add_smul_mul_diagonal`.
- `Matrix.IsZMatrix.exists_pos_diag_posDef_add_transpose_of_isPMatrix`,
  `Matrix.IsNonsingularMMatrix.exists_pos_diag_posDef_add_transpose`,
  `Matrix.IsZMatrix.exists_pos_diag_quadForm_ge_of_isPMatrix`,
  `Matrix.IsNonsingularMMatrix.exists_pos_diag_quadForm_ge`,
  `Matrix.isPMatrix_of_forall_ne_zero_exists_pos_diag_quadForm_pos`,
  `Matrix.IsPMatrix.exists_pos_diag_quadForm_pos`,
  `Matrix.isPMatrix_iff_forall_ne_zero_exists_pos_diag_quadForm_pos`.
- `Matrix.det_ne_zero_iff_mul_transpose_posDef`,
  `Matrix.det_ne_zero_iff_transpose_mul_posDef`,
  `Matrix.exists_unit_singularVecPair_of_singularValues`,
  `Matrix.le_singularValues_of_mul_norm_le`,
  `Matrix.det_ne_zero_iff_forall_singularValues_pos`,
  `Matrix.det_ne_zero_of_forall_singularValues_pos`.
- `Matrix.exists_isPMatrix_det_diagonal_add_mul_one_sub_pos_twoByTwo`,
  `Matrix.exists_isNonsingularMMatrix_posDef_add_transpose_twoByTwo`,
  `Matrix.exists_not_isPMatrix_det_diagonal_add_mul_one_sub_zero_twoByTwo`.
-/

@[expose] public section

namespace Matrix

/-! ### Diagonal convex-combination determinant positivity for P-matrices -/

section DiagConvex

private def filterComplEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    ↥s ⊕ ↥(sᶜ) ≃ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if hx : x ∈ s then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
  left_inv
    | Sum.inl ⟨x, hx⟩ => by simp [hx]
    | Sum.inr ⟨x, hx⟩ => by simp [Finset.mem_compl.mp hx]
  right_inv x := by by_cases hx : x ∈ s <;> simp [hx]

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- **Diagonal convex-combination determinant positivity**: for any P-matrix `A` over a linearly
ordered field and any diagonal weight vector `d` with entries in `[0, 1]`, the matrix
`diagonal d + A * diagonal (fun i ↦ 1 - d i)` has strictly positive determinant. -/
theorem IsPMatrix.det_diagonal_add_mul_one_sub_diagonal_pos {A : Matrix ι ι R} (hA : A.IsPMatrix)
    {d : ι → R} (hd : ∀ i, d i ∈ Set.Icc (0 : R) 1) :
    0 < (diagonal d + A * diagonal (fun i ↦ 1 - d i)).det := by
  let M : Matrix ι ι R := diagonal d + A * diagonal (fun i ↦ 1 - d i)
  let s : Finset ι := Finset.univ.filter fun i ↦ d i < 1
  have hd_eq_one : ∀ i : ↥(sᶜ), d i.val = 1 := fun i ↦ by
    have hnot : ¬ d i.val < 1 := by
      simpa [s, Finset.mem_compl, Finset.mem_filter] using i.property
    exact le_antisymm (hd i.val).2 (not_lt.mp hnot)
  have hblocks : M.submatrix (filterComplEquiv s) (filterComplEquiv s) =
      fromBlocks (M.submatrix (Subtype.val : ↥s → ι) Subtype.val) 0
        (M.submatrix (Subtype.val : ↥(sᶜ) → ι) (Subtype.val : ↥s → ι)) 1 := by
    ext (r | r) (c | c)
    · rfl
    · have hne : (r : ι) ≠ c.val := fun h ↦ (Finset.mem_compl.mp c.property) (h ▸ r.property)
      simp [M, filterComplEquiv, diagonal_apply_ne _ hne, hd_eq_one c]
    · rfl
    · by_cases hrc : r = c
      · subst hrc
        simp [M, filterComplEquiv, hd_eq_one r]
      · have hne : (r : ι) ≠ c.val := fun h ↦ hrc (Subtype.ext h)
        simp [M, filterComplEquiv, hrc, hne, hd_eq_one c]
  have hdet_eq : M.det = (M.submatrix (Subtype.val : ↥s → ι) Subtype.val).det := by
    rw [← det_submatrix_equiv_self (filterComplEquiv s), hblocks, det_fromBlocks_zero₁₂,
      det_one, mul_one]
  let q : s → R := fun j ↦ d j.val / (1 - d j.val)
  let w : s → R := fun j ↦ 1 - d j.val
  have hw_pos : ∀ j : s, 0 < w j := fun j ↦
    sub_pos.mpr (Finset.mem_filter.mp j.property).2
  have hq_nn : ∀ j : s, 0 ≤ q j := fun j ↦ div_nonneg (hd j.val).1 (hw_pos j).le
  have hfac : M.submatrix (Subtype.val : ↥s → ι) Subtype.val =
      (A.submatrix (Subtype.val : ↥s → ι) Subtype.val + diagonal q) * diagonal w := by
    rw [add_mul, diagonal_mul_diagonal]
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp [M, q, w, div_mul_cancel₀ _ (hw_pos r).ne', add_comm]
    · have hne : (r : ι) ≠ c.val := fun h ↦ hrc (Subtype.ext h)
      simp [M, hrc, hne, w]
  rw [show diagonal d + A * diagonal (fun i ↦ 1 - d i) = M from rfl, hdet_eq, hfac, det_mul,
    det_diagonal]
  exact mul_pos
    (((hA.submatrix_injective Subtype.val_injective).add_diagonal hq_nn).det_pos)
    (Finset.prod_pos fun j _ ↦ hw_pos j)

/-- Positive-scalar diagonal convex-combination determinant positivity for a P-matrix: for `0 < t`
and `d i ∈ [0, 1]`, `det (diagonal d + (t • A) * diagonal (1 - d)) > 0`. -/
theorem IsPMatrix.det_diagonal_add_smul_mul_one_sub_diagonal_pos {A : Matrix ι ι R}
    (hA : A.IsPMatrix) {d : ι → R} (hd : ∀ i, d i ∈ Set.Icc (0 : R) 1) {t : R} (ht : 0 < t) :
    0 < (diagonal d + (t • A) * diagonal (fun i ↦ 1 - d i)).det :=
  (hA.smul ht).det_diagonal_add_mul_one_sub_diagonal_pos hd

/-- Complementary diagonal convex-combination determinant positivity for a P-matrix: for `0 < t`
and `s i ∈ [0, 1]`, `det (diagonal (1 - s) + (t • A) * diagonal s) > 0`. -/
theorem IsPMatrix.det_one_sub_diagonal_add_smul_mul_diagonal_pos {A : Matrix ι ι R}
    (hA : A.IsPMatrix) {s : ι → R} (hs : ∀ i, s i ∈ Set.Icc (0 : R) 1) {t : R} (ht : 0 < t) :
    0 < (diagonal (fun i ↦ 1 - s i) + (t • A) * diagonal s).det := by
  have hd : ∀ i, (1 - s i) ∈ Set.Icc (0 : R) 1 := fun i ↦
    ⟨sub_nonneg.mpr (hs i).2, sub_le_self 1 (hs i).1⟩
  have hsub : (fun i ↦ 1 - (1 - s i)) = s := funext fun i ↦ sub_sub_cancel 1 (s i)
  simpa [hsub] using hA.det_diagonal_add_smul_mul_one_sub_diagonal_pos hd ht

/-- Invertibility of `diagonal d + (t • A) * diagonal (fun i ↦ 1 - d i)` for a P-matrix `A`,
`d i ∈ [0, 1]`, and `0 < t`. -/
theorem IsPMatrix.isUnit_diagonal_add_smul_mul_one_sub_diagonal {A : Matrix ι ι R}
    (hA : A.IsPMatrix) {d : ι → R} (hd : ∀ i, d i ∈ Set.Icc (0 : R) 1) {t : R} (ht : 0 < t) :
    IsUnit (diagonal d + (t • A) * diagonal (fun i ↦ 1 - d i)) :=
  isUnit_iff_isUnit_det _ |>.mpr
    (hA.det_diagonal_add_smul_mul_one_sub_diagonal_pos hd ht).ne'.isUnit

/-- Invertibility of `diagonal (fun i ↦ 1 - s i) + (t • A) * diagonal s` for a P-matrix `A`,
`s i ∈ [0, 1]`, and `0 < t`. -/
theorem IsPMatrix.isUnit_one_sub_diagonal_add_smul_mul_diagonal {A : Matrix ι ι R}
    (hA : A.IsPMatrix) {s : ι → R} (hs : ∀ i, s i ∈ Set.Icc (0 : R) 1) {t : R} (ht : 0 < t) :
    IsUnit (diagonal (fun i ↦ 1 - s i) + (t • A) * diagonal s) :=
  isUnit_iff_isUnit_det _ |>.mpr
    (hA.det_one_sub_diagonal_add_smul_mul_diagonal_pos hs ht).ne'.isUnit

end DiagConvex

section DiagConvexEuclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma bijective_toEuclideanLin_of_isUnit {M : Matrix ι ι ℝ} (hM : IsUnit M) :
    Function.Bijective M.toEuclideanLin := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  refine Function.bijective_iff_has_inverse.mpr ⟨M⁻¹.toEuclideanLin, fun x ↦ ?_, fun x ↦ ?_⟩
  · apply WithLp.ofLp_injective 2
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  · apply WithLp.ofLp_injective 2
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]

/-- Bijectivity on `EuclideanSpace ℝ ι` of `diagonal d + (t • A) * diagonal (1 - d)` for a real
P-matrix `A`, `d i ∈ [0, 1]`, and `0 < t`. -/
theorem IsPMatrix.bijective_toEuclideanLin_diagonal_add_smul_mul_one_sub_diagonal
    {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    Function.Bijective (diagonal d + (t • A) * diagonal (fun i ↦ 1 - d i)).toEuclideanLin :=
  bijective_toEuclideanLin_of_isUnit (hA.isUnit_diagonal_add_smul_mul_one_sub_diagonal hd ht)

/-- Bijectivity of the `ContinuousLinearMap` induced on `EuclideanSpace ℝ ι` by
`diagonal d + (t • A) * diagonal (1 - d)` for a real P-matrix `A`, `d i ∈ [0, 1]`, and `0 < t`. -/
theorem IsPMatrix.bijective_toContinuousLinearMap_diagonal_add_smul_mul_one_sub_diagonal
    {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    Function.Bijective
      (diagonal d + (t • A) * diagonal (fun i ↦ 1 - d i)).toEuclideanLin.toContinuousLinearMap :=
  hA.bijective_toEuclideanLin_diagonal_add_smul_mul_one_sub_diagonal hd ht

/-- Bijectivity on `EuclideanSpace ℝ ι` of `diagonal (1 - s) + (t • A) * diagonal s` for a real
P-matrix `A`, `s i ∈ [0, 1]`, and `0 < t`. -/
theorem IsPMatrix.bijective_toEuclideanLin_one_sub_diagonal_add_smul_mul_diagonal
    {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) {s : ι → ℝ} (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    Function.Bijective (diagonal (fun i ↦ 1 - s i) + (t • A) * diagonal s).toEuclideanLin :=
  bijective_toEuclideanLin_of_isUnit (hA.isUnit_one_sub_diagonal_add_smul_mul_diagonal hs ht)

end DiagConvexEuclidean

/-! ### Lyapunov diagonal stability of nonsingular M-matrices and P-matrix quadratic criteria -/

section LyapunovStability

private lemma exists_pos_quadForm_ge_of_posDef {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hB : B.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℝ, c * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (B *ᵥ x) := by
  classical
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · let hH := hB.isHermitian
    let c : ℝ := Finset.univ.inf' hne hH.eigenvalues
    have hc_pos : 0 < c := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hB.eigenvalues_pos i
    have hc_le : ∀ i, c ≤ hH.eigenvalues i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    have hU_mul : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    have hspec : B = U * diagonal hH.eigenvalues * Uᴴ := by
      have h := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      exact h
    have hdiag : diagonal (fun i ↦ hH.eigenvalues i - c) =
        diagonal hH.eigenvalues - c • (1 : Matrix ι ι ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hdiff : B - c • (1 : Matrix ι ι ℝ) =
        U * diagonal (fun i ↦ hH.eigenvalues i - c) * Uᴴ := by
      symm
      rw [hdiag, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul,
        ← hspec]
    have hpsd : (B - c • (1 : Matrix ι ι ℝ)).PosSemidef := by
      rw [hdiff]
      exact (posSemidef_diagonal_iff.mpr fun i ↦
        sub_nonneg.mpr (hc_le i)).mul_mul_conjTranspose_same U
    refine ⟨c, hc_pos, fun x ↦ ?_⟩
    have h0 : 0 ≤ x ⬝ᵥ ((B - c • (1 : Matrix ι ι ℝ)) *ᵥ x) := by
      simpa using hpsd.dotProduct_mulVec_nonneg x
    have hexp : x ⬝ᵥ ((B - c • (1 : Matrix ι ι ℝ)) *ᵥ x) =
        x ⬝ᵥ (B *ᵥ x) - c * ∑ i, x i ^ 2 := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      simp [dotProduct, sq]
    linarith
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp
      (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne))
    exact ⟨1, zero_lt_one, fun x ↦ by simp [dotProduct]⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lyapunov diagonal stability (Z-matrix + P-matrix form)**: if `A : Matrix ι ι ℝ` is both a
Z-matrix and a P-matrix, then there exists a strictly positive diagonal scaling `d : ι → ℝ` such
that `diagonal d * A + Aᵀ * diagonal d` is positive definite. -/
theorem IsZMatrix.exists_pos_diag_posDef_add_transpose_of_isPMatrix {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hP : A.IsPMatrix) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (diagonal d * A + Aᵀ * diagonal d).PosDef := by
  obtain ⟨u, hu1, hAu1⟩ := hP.exists_pos_mulVec_pos
  obtain ⟨v, hv1, hATv1⟩ := hP.transpose.exists_pos_mulVec_pos
  have hu_pos : ∀ i, 0 < u i := fun i ↦ lt_of_lt_of_le zero_lt_one (hu1 i)
  have hv_pos : ∀ i, 0 < v i := fun i ↦ lt_of_lt_of_le zero_lt_one (hv1 i)
  let d : ι → ℝ := fun i ↦ v i / u i
  have hd_pos : ∀ i, 0 < d i := fun i ↦ div_pos (hv_pos i) (hu_pos i)
  let B : Matrix ι ι ℝ := diagonal d * A + Aᵀ * diagonal d
  have hB_symm : B.IsSymm := by
    rw [IsSymm, transpose_add, transpose_mul, transpose_mul, diagonal_transpose,
      transpose_transpose, add_comm]
  have hB_z : B.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    change (diagonal d * A) i j + (Aᵀ * diagonal d) i j ≤ 0
    rw [diagonal_mul, mul_diagonal, transpose_apply]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (hd_pos i).le (hZ.offDiag_nonpos hij))
      (mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hij.symm) (hd_pos j).le)
  have hBu_pos : ∀ i, 0 < (B *ᵥ u) i := fun i ↦ by
    have hdu : diagonal d *ᵥ u = v := by
      ext j
      simp [d, mulVec_diagonal, div_mul_cancel₀ _ (hu_pos j).ne']
    have h1 : (B *ᵥ u) i = d i * (A *ᵥ u) i + (Aᵀ *ᵥ v) i := by
      change ((diagonal d * A + Aᵀ * diagonal d) *ᵥ u) i = d i * (A *ᵥ u) i + (Aᵀ *ᵥ v) i
      rw [add_mulVec, Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec, hdu, mulVec_diagonal]
    rw [h1]
    exact add_pos (mul_pos (hd_pos i) (lt_of_lt_of_le zero_lt_one (hAu1 i)))
      (lt_of_lt_of_le zero_lt_one (hATv1 i))
  let M : Matrix ι ι ℝ := B * diagonal u
  have hM_off : ∀ i j, j ≠ i → M i j ≤ 0 := fun i j hji ↦ by
    simp only [M, mul_diagonal]
    exact mul_nonpos_of_nonpos_of_nonneg (hB_z.offDiag_nonpos hji.symm) (hu_pos j).le
  have hM_rowSum : ∀ i, ∑ j, M i j = (B *ᵥ u) i := fun i ↦ by
    simp [M, mulVec, dotProduct, mul_diagonal]
  have hM_offSum : ∀ i, M.offDiagRowSum i = M i i - (B *ᵥ u) i := fun i ↦ by
    rw [offDiagRowSum_def]
    have hneg : ∑ j ∈ Finset.univ.erase i, ‖M i j‖ = -∑ j ∈ Finset.univ.erase i, M i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonpos (hM_off i j (Finset.mem_erase.mp hj).1)]
    have hsplit : M i i + ∑ j ∈ Finset.univ.erase i, M i j = (B *ᵥ u) i := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hM_rowSum]
    linarith
  have hM_diag : ∀ i, 0 < M i i := fun i ↦ by
    have hnn : 0 ≤ M.offDiagRowSum i := offDiagRowSum_nonneg M i
    linarith [hM_offSum i, hBu_pos i]
  have hM_dom : M.IsStrictlyRowDiagDominant := fun i ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (hM_diag i), hM_offSum i]
    linarith [hBu_pos i]
  have hB_P : B.IsPMatrix :=
    (isPMatrix_mul_diagonal_iff hu_pos).mp
      (isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hM_dom hM_diag)
  exact ⟨d, hd_pos, hB_symm.posDef_of_isPMatrix hB_P⟩

/-- **Lyapunov diagonal stability of nonsingular M-matrices**: every real nonsingular M-matrix `A`
admits a strictly positive diagonal scaling `d : ι → ℝ` such that
`diagonal d * A + Aᵀ * diagonal d` is positive definite. -/
theorem IsNonsingularMMatrix.exists_pos_diag_posDef_add_transpose {A : Matrix ι ι ℝ}
    (hM : A.IsNonsingularMMatrix) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (diagonal d * A + Aᵀ * diagonal d).PosDef :=
  let ⟨hZ, hP⟩ := isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mp hM
  hZ.exists_pos_diag_posDef_add_transpose_of_isPMatrix hP

/-- Uniform diagonally weighted quadratic coercivity for a real Z-matrix that is a P-matrix:
there exist `d > 0` and `c > 0` with `c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ ((diagonal d * A) *ᵥ x)` for all
`x : ι → ℝ`. -/
theorem IsZMatrix.exists_pos_diag_quadForm_ge_of_isPMatrix {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hP : A.IsPMatrix) :
    ∃ (d : ι → ℝ) (c : ℝ), (∀ i, 0 < d i) ∧ 0 < c ∧
      ∀ x : ι → ℝ, c * (∑ i, x i ^ 2) ≤ x ⬝ᵥ ((diagonal d * A) *ᵥ x) := by
  obtain ⟨d, hd, hposDef⟩ := hZ.exists_pos_diag_posDef_add_transpose_of_isPMatrix hP
  obtain ⟨c, hc, hbound⟩ := exists_pos_quadForm_ge_of_posDef hposDef
  refine ⟨d, c / 2, hd, half_pos hc, fun x ↦ ?_⟩
  have hsym : x ⬝ᵥ ((diagonal d * A + Aᵀ * diagonal d) *ᵥ x) =
      2 * (x ⬝ᵥ ((diagonal d * A) *ᵥ x)) := by
    have htr : x ⬝ᵥ ((Aᵀ * diagonal d) *ᵥ x) = x ⬝ᵥ ((diagonal d * A) *ᵥ x) := by
      rw [show Aᵀ * diagonal d = (diagonal d * A)ᵀ by rw [transpose_mul, diagonal_transpose],
        dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [add_mulVec, dotProduct_add, htr, two_mul]
  linarith [hbound x]

/-- Uniform diagonally weighted quadratic coercivity for a real nonsingular M-matrix: there exist
`d > 0` and `c > 0` with `c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ ((diagonal d * A) *ᵥ x)` for all `x : ι → ℝ`. -/
theorem IsNonsingularMMatrix.exists_pos_diag_quadForm_ge {A : Matrix ι ι ℝ}
    (hM : A.IsNonsingularMMatrix) :
    ∃ (d : ι → ℝ) (c : ℝ), (∀ i, 0 < d i) ∧ 0 < c ∧
      ∀ x : ι → ℝ, c * (∑ i, x i ^ 2) ≤ x ⬝ᵥ ((diagonal d * A) *ᵥ x) :=
  let ⟨hZ, hP⟩ := isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mp hM
  hZ.exists_pos_diag_quadForm_ge_of_isPMatrix hP

/-- **Pointwise quadratic diagonal-scaling criterion for P-matrices**: if every nonzero vector
`x : ι → ℝ` admits a positive diagonal scaling `d` with `0 < x ⬝ᵥ ((diagonal d * A) *ᵥ x)`, then
`A` is a P-matrix. -/
theorem isPMatrix_of_forall_ne_zero_exists_pos_diag_quadForm_pos {A : Matrix ι ι ℝ}
    (h : ∀ x : ι → ℝ, x ≠ 0 →
      ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ 0 < x ⬝ᵥ ((diagonal d * A) *ᵥ x)) :
    A.IsPMatrix := by
  refine isPMatrix_of_forall_exists_mul_mulVec_pos fun x hx ↦ ?_
  obtain ⟨d, hd, hpos⟩ := h x hx
  have hsum : x ⬝ᵥ ((diagonal d * A) *ᵥ x) = ∑ i, d i * (x i * (A *ᵥ x) i) := by
    rw [← mulVec_mulVec]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum] at hpos
  by_contra hno
  push Not at hno
  have hle : ∑ i, d i * (x i * (A *ᵥ x) i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hd i).le (hno i)
  linarith

/-- Forward pointwise quadratic diagonal-scaling property of real P-matrices: every nonzero
`x : ι → ℝ` admits a positive diagonal scaling `d` with `0 < x ⬝ᵥ ((diagonal d * A) *ᵥ x)`. -/
theorem IsPMatrix.exists_pos_diag_quadForm_pos {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) {x : ι → ℝ}
    (hx : x ≠ 0) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ 0 < x ⬝ᵥ ((diagonal d * A) *ᵥ x) := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_mul_mulVec_pos hx
  let rem : ℝ := ∑ i ∈ Finset.univ.erase i₀, |x i * (A *ᵥ x) i|
  let M : ℝ := (rem + 1) / (x i₀ * (A *ᵥ x) i₀)
  have hrem : 0 ≤ rem := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM : 0 < M := div_pos (by linarith) hi₀
  let d : ι → ℝ := fun i ↦ if i = i₀ then M else 1
  refine ⟨d, fun i ↦ by by_cases hi : i = i₀ <;> simp [d, hi, hM], ?_⟩
  have hsum : x ⬝ᵥ ((diagonal d * A) *ᵥ x) = ∑ i, d i * (x i * (A *ᵥ x) i) := by
    rw [← mulVec_mulVec]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hhead : d i₀ * (x i₀ * (A *ᵥ x) i₀) = rem + 1 := by
    simp only [d, ↓reduceIte, M]
    exact div_mul_cancel₀ _ hi₀.ne'
  have htail : -rem ≤ ∑ i ∈ Finset.univ.erase i₀, d i * (x i * (A *ᵥ x) i) := by
    rw [show -rem = ∑ i ∈ Finset.univ.erase i₀, -|x i * (A *ᵥ x) i| by
      simp [rem, Finset.sum_neg_distrib]]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [d, (Finset.mem_erase.mp hi).1, ↓reduceIte, one_mul]
    exact neg_abs_le _
  linarith

/-- **Quadratic diagonal-scaling characterization of real P-matrices**: `A : Matrix ι ι ℝ` is a
P-matrix if and only if every nonzero `x : ι → ℝ` admits a positive diagonal scaling `d` with
`0 < x ⬝ᵥ ((diagonal d * A) *ᵥ x)`. -/
theorem isPMatrix_iff_forall_ne_zero_exists_pos_diag_quadForm_pos {A : Matrix ι ι ℝ} :
    A.IsPMatrix ↔
      ∀ x : ι → ℝ, x ≠ 0 →
        ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ 0 < x ⬝ᵥ ((diagonal d * A) *ᵥ x) :=
  ⟨fun hA _ hx ↦ hA.exists_pos_diag_quadForm_pos hx,
    isPMatrix_of_forall_ne_zero_exists_pos_diag_quadForm_pos⟩

end LyapunovStability

/-! ### Gram nonsingularity and Euclidean singular-value bridges -/

section GramAndSingularValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix has nonzero determinant if and only if its row Gram matrix `A * Aᵀ` is
positive definite. -/
theorem det_ne_zero_iff_mul_transpose_posDef {A : Matrix ι ι ℝ} :
    A.det ≠ 0 ↔ (A * Aᵀ).PosDef := by
  have hpsd : (A * Aᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A
  rw [hpsd.posDef_iff_det_ne_zero, det_mul, det_transpose, mul_self_ne_zero]

/-- A real square matrix has nonzero determinant if and only if its column Gram matrix `Aᵀ * A` is
positive definite. -/
theorem det_ne_zero_iff_transpose_mul_posDef {A : Matrix ι ι ℝ} :
    A.det ≠ 0 ↔ (Aᵀ * A).PosDef := by
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  rw [hpsd.posDef_iff_det_ne_zero, det_mul, det_transpose, mul_self_ne_zero]

/-- For every singular-value index `k < Fintype.card ι` of a real square matrix `A`, there exist
unit vectors `u, v : EuclideanSpace ℝ ι` satisfying `A.toEuclideanLin v = σ_k • u`. -/
theorem exists_unit_singularVecPair_of_singularValues (A : Matrix ι ι ℝ) {k : ℕ}
    (hk : k < Fintype.card ι) :
    ∃ u v : EuclideanSpace ℝ ι,
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ A.toEuclideanLin v = A.toEuclideanLin.singularValues k • u := by
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) := ⟨k, by rwa [finrank_euclideanSpace]⟩
  let v : EuclideanSpace ℝ ι := A.toEuclideanLin.rightSingularBasis idx
  have hv : ‖v‖ = 1 := A.toEuclideanLin.rightSingularBasis.norm_eq_one idx
  by_cases hσ : A.toEuclideanLin.singularValues k = 0
  · refine ⟨v, v, hv, hv, ?_⟩
    have h0 : A.toEuclideanLin v = 0 :=
      (A.toEuclideanLin.apply_rightSingularBasis_eq_zero_iff (i := idx)).mpr hσ
    simp [h0, hσ]
  · let u : EuclideanSpace ℝ ι := A.toEuclideanLin.leftSingularVector idx
    have hu : ‖u‖ = 1 := A.toEuclideanLin.orthonormal_leftSingularVector.1 ⟨idx, hσ⟩
    refine ⟨u, v, hu, hv, ?_⟩
    simpa [u, v, idx] using A.toEuclideanLin.apply_rightSingularBasis idx

/-- If a real matrix `A : Matrix m n ℝ` satisfies the uniform Euclidean coercivity bound
`c * ‖v‖ ≤ ‖A.toEuclideanLin v‖` for all `v : EuclideanSpace ℝ n`, then every singular value at
index `k < Fintype.card n` is at least `c`. -/
theorem le_singularValues_of_mul_norm_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {c : ℝ} (h : ∀ v : EuclideanSpace ℝ n, c * ‖v‖ ≤ ‖A.toEuclideanLin v‖)
    {k : ℕ} (hk : k < Fintype.card n) :
    c ≤ A.toEuclideanLin.singularValues k := by
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) := ⟨k, by rwa [finrank_euclideanSpace]⟩
  have h1 := h (A.toEuclideanLin.rightSingularBasis idx)
  simpa [idx, OrthonormalBasis.norm_eq_one, LinearMap.norm_apply_rightSingularBasis] using h1

/-- A real square matrix has nonzero determinant if and only if all `Fintype.card ι` of its
Euclidean singular values are strictly positive. -/
theorem det_ne_zero_iff_forall_singularValues_pos {A : Matrix ι ι ℝ} :
    A.det ≠ 0 ↔ ∀ k < Fintype.card ι, 0 < A.toEuclideanLin.singularValues k := by
  rw [← finrank_euclideanSpace (𝕜 := ℝ) (ι := ι),
    ← LinearMap.injective_iff_forall_lt_finrank_singularValues_pos,
    ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  constructor
  · intro hinj x y hxy
    apply WithLp.ofLp_injective 2
    exact hinj (by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hxy)
  · intro hinj x y hxy
    have h := congrArg WithLp.ofLp (hinj (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 y) (by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toLpLin_apply] using hxy))
    simpa using h

/-- If all `Fintype.card ι` Euclidean singular values of a real square matrix `A` are strictly
positive, then `A.det ≠ 0`. -/
theorem det_ne_zero_of_forall_singularValues_pos {A : Matrix ι ι ℝ}
    (h : ∀ k < Fintype.card ι, 0 < A.toEuclideanLin.singularValues k) : A.det ≠ 0 :=
  det_ne_zero_iff_forall_singularValues_pos.mpr h

end GramAndSingularValues

/-! ### Non-degenerate `Fin 2` witnesses -/

section Witnesses

/-- Non-degenerate `Fin 2` witness for diagonal convex-combination determinant positivity: a
non-symmetric real P-matrix together with mixed weights `d = (1/2, 1)` having both `d 0 < 1` and
`d 1 = 1` produces a strictly positive determinant. -/
theorem exists_isPMatrix_det_diagonal_add_mul_one_sub_pos_twoByTwo :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      A.IsPMatrix ∧ ¬ A.IsSymm ∧ (∀ i, d i ∈ Set.Icc (0 : ℝ) 1) ∧
        d 0 < 1 ∧ d 1 = 1 ∧ 0 < (diagonal d + A * diagonal (fun i ↦ 1 - d i)).det := by
  obtain ⟨A, hP, hns, _⟩ := exists_isPMatrix_not_isSymm_twoByTwo
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) else 1
  have hd : ∀ i : Fin 2, d i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> norm_num [d]
  exact ⟨A, d, hP, hns, hd, by norm_num [d], by norm_num [d],
    hP.det_diagonal_add_mul_one_sub_diagonal_pos hd⟩

/-- Non-degenerate `Fin 2` witness for Lyapunov diagonal stability of nonsingular M-matrices: the
non-symmetric nonsingular M-matrix `[[2, -1], [-3, 2]]` fails `(A + Aᵀ).PosDef` (so trivial uniform
scaling is insufficient), yet admits a positive diagonal scaling `d = (3, 1)` making
`diagonal d * A + Aᵀ * diagonal d` positive definite. -/
theorem exists_isNonsingularMMatrix_posDef_add_transpose_twoByTwo :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      A.IsNonsingularMMatrix ∧ ¬ A.IsSymm ∧ ¬ (A + Aᵀ).PosDef ∧
        (∀ i, 0 < d i) ∧ (diagonal d * A + Aᵀ * diagonal d).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2
      | 0, 1 => -1
      | 1, 0 => -3
      | 1, 1 => 2
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hP : A.IsPMatrix := by
    rw [isPMatrix_iff]
    intro s hs
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · have hs_univ : s = Finset.univ := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hs_univ, principalMinor_univ, det_fin_two]
      norm_num [A]
    · have hs0 : s = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hs0, principalMinor_singleton]; norm_num [A]
    · have hs1 : s = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hs1, principalMinor_singleton]; norm_num [A]
    · exfalso
      obtain ⟨i, hi⟩ := hs
      fin_cases i <;> contradiction
  have hM : A.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hP⟩
  have hns : ¬ A.IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    norm_num [A] at h01
  have hnot_unif : ¬ (A + Aᵀ).PosDef := fun hpd ↦ by
    have hdet := hpd.det_pos
    rw [det_fin_two] at hdet
    norm_num [A, Function.swap] at hdet
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal d * A + Aᵀ * diagonal d
  have hB_symm : B.IsSymm := by
    rw [IsSymm, transpose_add, transpose_mul, transpose_mul, diagonal_transpose,
      transpose_transpose, add_comm]
  have hB_pd : B.PosDef := by
    refine hB_symm.posDef_of_isPMatrix ?_
    rw [isPMatrix_iff]
    intro s hs
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · have hs_univ : s = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hs_univ, principalMinor_univ, det_fin_two]
      norm_num [B, A, d, diagonal_mul, mul_diagonal, Function.swap]
    · have hs0 : s = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hs0, principalMinor_singleton]
      norm_num [B, A, d, diagonal_mul, mul_diagonal, Function.swap]
    · have hs1 : s = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hs1, principalMinor_singleton]
      norm_num [B, A, d, diagonal_mul, mul_diagonal, Function.swap]
    · exfalso
      obtain ⟨i, hi⟩ := hs
      fin_cases i <;> contradiction
  exact ⟨A, d, hM, hns, hnot_unif, hd, hB_pd⟩

/-- Sharpness counterexample on `Fin 2`: dropping `Matrix.IsPMatrix` allows a symmetric matrix `B`
with strictly positive diagonal and strictly interior weights `d = (1/2, 1/2)` to yield a singular
convex combination `diagonal d + B * diagonal (1 - d)` with determinant `0`. -/
theorem exists_not_isPMatrix_det_diagonal_add_mul_one_sub_zero_twoByTwo :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      (∀ i, 0 < B i i) ∧ ¬ B.IsPMatrix ∧ (∀ i, d i ∈ Set.Icc (0 : ℝ) 1) ∧
        (diagonal d + B * diagonal (fun i ↦ 1 - d i)).det = 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 2
      | 1, 0 => 2
      | 1, 1 => 1
  let d : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hdiag : ∀ i : Fin 2, 0 < B i i := fun i ↦ by fin_cases i <;> norm_num [B]
  have hnotP : ¬ B.IsPMatrix := fun hP ↦ by
    have hdet := hP.det_pos
    rw [det_fin_two] at hdet
    norm_num [B] at hdet
  have hd : ∀ i : Fin 2, d i ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by norm_num [d]
  have hdet0 : (diagonal d + B * diagonal (fun i ↦ 1 - d i)).det = 0 := by
    rw [det_fin_two]
    norm_num [B, d, mul_diagonal]
  exact ⟨B, d, hdiag, hnotP, hd, hdet0⟩

end Witnesses

end Matrix
