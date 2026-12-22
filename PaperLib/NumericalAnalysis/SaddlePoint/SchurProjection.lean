module

public import PaperLib.KnotTheory.TristramLevine.Nullity
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import PaperLib.Analysis.Matrix.PencilInertia
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Symmetric Indefinite Saddle-Point Block Inverses, Haynsworth Inertia, and Schur-Projected Hessians

Domain-agnostic numerical linear algebra for $2 \times 2$ symmetric indefinite saddle-point
matrices and Schur-projected Hessians under standard Lean axioms:

1. **Canonical symmetric indefinite $2 \times 2$ saddle-point matrix (`Matrix.saddlePointMatrix`)**:
   block LDU factorization, factored and explicit block inverse over any commutative ring,
   determinant and nonsingularity criteria, `HasFullRowRank.card_le`, and exact Haynsworth inertia
   (`posInertia = |m|`, `negInertia = |n|`, `nullity = 0`, `signature = |m| - |n|`).
2. **Schur-projected Hessian (`Matrix.schurProjHessian`)**: $H^{-1}$-idempotence of
   $\bar{H}_A = A^{\top}(A H^{-1} A^{\top})^{-1} A$ and $H - \bar{H}_A$, positive semidefiniteness
   of $\bar{H}_A$, $H - \bar{H}_A$, and $H^{-1}(H - \bar{H}_A)H^{-1}$, full-column-rank congruence
   rank preservation (`Matrix.rank_mul_mul_transpose_eq_of_injective`), kernel identity
   $\ker(H - \bar{H}_A) = \mathrm{range}(H^{-1} A^{\top})$, exact ranks $|m|$ and $|n| - |m|$, and
   exact boundary specializations ($\bar{H}_A = H$ when $|m| = |n|$ and $\bar{H}_A = 0$ when
   `IsEmpty m`).
3. **Concrete `[Nontrivial]` witnesses**: `Fin 2` / `Fin 1` positive witness and a singular
   counterexample when full row rank fails.

## Main declarations

- Saddle-point matrix & inertia: `Matrix.saddlePointMatrix`, `Matrix.saddlePointMatrix_def`,
  `Matrix.saddlePointMatrix_toBlocks₁₁`, `Matrix.saddlePointMatrix_toBlocks₁₂`,
  `Matrix.saddlePointMatrix_toBlocks₂₁`, `Matrix.saddlePointMatrix_toBlocks₂₂`,
  `Matrix.saddlePointMatrix_mulVec_sumElim`, `Matrix.isSymm_saddlePointMatrix`,
  `Matrix.isHermitian_saddlePointMatrix`, `Matrix.fromBlocks_zero₂₂_eq_ldu`,
  `Matrix.fromBlocks_zero₂₂_inv_eq_factor`, `Matrix.saddlePointMatrix_eq_ldu`,
  `Matrix.saddlePointMatrix_inv_eq`, `Matrix.det_saddlePointMatrix`,
  `Matrix.isUnit_saddlePointMatrix_of_isUnit`, `Matrix.HasFullRowRank.card_le`,
  `Matrix.isUnit_saddlePointMatrix_of_posDef`, `Matrix.posInertia_saddlePointMatrix`,
  `Matrix.negInertia_saddlePointMatrix`, `Matrix.nullity_saddlePointMatrix`,
  `Matrix.signature_saddlePointMatrix`.
- Schur-projected Hessian & full-column-rank congruence: `Matrix.schurProjHessian`,
  `Matrix.schurProjHessian_def`, `Matrix.schurProjHessian_zero_right`,
  `Matrix.schurProjHessian_of_isEmpty`, `Matrix.isSymm_schurProjHessian`,
  `Matrix.posSemidef_schurProjHessian`, `Matrix.schurProjHessian_mul_inv_mul_transpose`,
  `Matrix.schurProjHessian_mul_inv_mul_self`, `Matrix.sub_schurProjHessian_mul_inv_mul_self`,
  `Matrix.posSemidef_sub_schurProjHessian`, `Matrix.inv_sub_inv_mul_schurProj_eq`,
  `Matrix.posSemidef_inv_mul_sub_schurProjHessian_mul_inv`,
  `Matrix.rank_mul_mul_transpose_eq_of_injective`, `Matrix.rank_schurProjHessian_le`,
  `Matrix.rank_schurProjHessian_eq`, `Matrix.ker_sub_schurProjHessian_eq_range_inv_mul_transpose`,
  `Matrix.finrank_ker_sub_schurProjHessian_eq`, `Matrix.rank_sub_schurProjHessian_eq`,
  `Matrix.rank_sub_schurProjHessian_le`, `Matrix.schurProjHessian_eq_self_of_card_eq`.
- Witnesses: `Matrix.exists_saddlePoint_schurProj_fin_two_witness`,
  `Matrix.exists_not_isUnit_saddlePointMatrix_fin_two`.

## References

* Samah Karim, Edgar Solomonik, *Efficient Preconditioners for Interior Point Methods via a New
  Schur Complement-Based Strategy*, arXiv:2104.12916 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Private Helpers -/

private lemma nonsing_inv_neg_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) : (-M)⁻¹ = -M⁻¹ :=
  Matrix.inv_eq_left_inv <| by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)]

private lemma isUnit_mul_inv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)

private lemma isUnit_inv_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)

private lemma posInertia_congr_eq {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.posInertia = hB.posInertia := by subst h; rfl

private lemma posDef_posInertia_eq_card {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) : hM.isHermitian.posInertia = Fintype.card ι := by
  classical
  have hneg := hM.posSemidef.negInertia_eq_zero
  have hsum := hM.isHermitian.posInertia_add_negInertia_add_nullity
  have hnull : M.nullity = 0 := (M.nullity_eq_zero_iff_det_ne_zero).mpr
    (isUnit_iff_ne_zero.mp (M.isUnit_iff_isUnit_det.mp hM.isUnit))
  omega

private lemma posDef_signature_eq_card {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) : Matrix.signature M = (Fintype.card ι : ℤ) := by
  classical
  have hP : IsUnit hM.invSqrt.det := (isUnit_iff_isUnit_det _).mp hM.isUnit_invSqrt
  have hdiag : hM.invSqrt * M * hM.invSqrtᵀ = diagonal (fun _ : ι ↦ (1 : ℝ)) := by
    rw [hM.isSymm_invSqrt.eq, hM.invSqrt_mul_self_mul_invSqrt, diagonal_one]
  rw [signature_eq_of_congr_diagonal hP hdiag]; simp

/-! ### 1. Canonical Symmetric Indefinite 2×2 Saddle-Point Matrix, LDU, Inverse, and Inertia -/

section SaddlePointBasic
variable {n m R : Type*}

/-- Canonical symmetric indefinite $2 \times 2$ saddle-point matrix `fromBlocks (-H) Aᵀ A 0`. -/
def saddlePointMatrix [Zero R] [Neg R] (H : Matrix n n R) (A : Matrix m n R) :
    Matrix (n ⊕ m) (n ⊕ m) R := fromBlocks (-H) Aᵀ A 0

/-- Definitional unfolding of `Matrix.saddlePointMatrix`. -/
theorem saddlePointMatrix_def [Zero R] [Neg R] (H : Matrix n n R) (A : Matrix m n R) :
    saddlePointMatrix H A = fromBlocks (-H) Aᵀ A 0 := by rfl

@[simp, grind =] theorem saddlePointMatrix_toBlocks₁₁ [Zero R] [Neg R] (H : Matrix n n R)
    (A : Matrix m n R) : (saddlePointMatrix H A).toBlocks₁₁ = -H := by rfl

@[simp, grind =] theorem saddlePointMatrix_toBlocks₁₂ [Zero R] [Neg R] (H : Matrix n n R)
    (A : Matrix m n R) : (saddlePointMatrix H A).toBlocks₁₂ = Aᵀ := by rfl

@[simp, grind =] theorem saddlePointMatrix_toBlocks₂₁ [Zero R] [Neg R] (H : Matrix n n R)
    (A : Matrix m n R) : (saddlePointMatrix H A).toBlocks₂₁ = A := by rfl

@[simp, grind =] theorem saddlePointMatrix_toBlocks₂₂ [Zero R] [Neg R] (H : Matrix n n R)
    (A : Matrix m n R) : (saddlePointMatrix H A).toBlocks₂₂ = 0 := by rfl

/-- Block matrix-vector evaluation of `saddlePointMatrix H A`. -/
@[simp, grind =]
theorem saddlePointMatrix_mulVec_sumElim [Fintype n] [Fintype m] [Ring R]
    (H : Matrix n n R) (A : Matrix m n R) (x : n → R) (y : m → R) :
    saddlePointMatrix H A *ᵥ Sum.elim x y = Sum.elim (-(H *ᵥ x) + Aᵀ *ᵥ y) (A *ᵥ x) := by
  rw [saddlePointMatrix_def, fromBlocks_mulVec, neg_mulVec, zero_mulVec, add_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- If `H` is symmetric, then `saddlePointMatrix H A` is symmetric. -/
theorem isSymm_saddlePointMatrix [Zero R] [Neg R] {H : Matrix n n R} (hH : H.IsSymm)
    (A : Matrix m n R) : (saddlePointMatrix H A).IsSymm := by
  rw [Matrix.IsSymm, saddlePointMatrix_def, fromBlocks_transpose, transpose_neg,
    transpose_transpose, transpose_zero, hH.eq]

/-- Over a trivial-star additive group, if `H` is Hermitian then `saddlePointMatrix H A` is
Hermitian. -/
theorem isHermitian_saddlePointMatrix [AddGroup R] [StarAddMonoid R] [TrivialStar R]
    {H : Matrix n n R} (hH : H.IsHermitian) (A : Matrix m n R) :
    (saddlePointMatrix H A).IsHermitian := by
  have hH' : Hᵀ = H := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hH.eq
  rw [Matrix.IsHermitian, saddlePointMatrix_def, fromBlocks_conjTranspose, conjTranspose_neg,
    conjTranspose_zero, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose, hH']

end SaddlePointBasic

section SaddlePointLDU
variable {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [CommRing R]

/-- Block LDU factorization of `fromBlocks E Aᵀ A 0` over a commutative ring when `E` is
invertible. -/
theorem fromBlocks_zero₂₂_eq_ldu {E : Matrix n n R} (A : Matrix m n R) (hE : IsUnit E) :
    fromBlocks E Aᵀ A 0 = fromBlocks 1 0 (A * E⁻¹) 1 *
      fromBlocks E 0 0 (-(A * E⁻¹ * Aᵀ)) * fromBlocks 1 (E⁻¹ * Aᵀ) 0 1 := by
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_assoc]
  rw [fromBlocks_inj]; refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, isUnit_mul_inv hE, Matrix.one_mul]
  · rw [isUnit_inv_mul hE, Matrix.mul_one]
  · rw [← Matrix.mul_assoc E⁻¹ E, isUnit_inv_mul hE, Matrix.one_mul, ← Matrix.mul_assoc,
      add_neg_cancel]

/-- Factored inverse of `fromBlocks E Aᵀ A 0` when both `E` and `A * E⁻¹ * Aᵀ` are invertible. -/
theorem fromBlocks_zero₂₂_inv_eq_factor {E : Matrix n n R} {A : Matrix m n R}
    (hE : IsUnit E) (hS : IsUnit (A * E⁻¹ * Aᵀ)) :
    (fromBlocks E Aᵀ A 0)⁻¹ = fromBlocks 1 (-(E⁻¹ * Aᵀ)) 0 1 *
      fromBlocks E⁻¹ 0 0 (-(A * E⁻¹ * Aᵀ)⁻¹) * fromBlocks 1 0 (-(A * E⁻¹)) 1 := by
  apply Matrix.inv_eq_left_inv; rw [fromBlocks_zero₂₂_eq_ldu A hE]
  have hL : fromBlocks (1 : Matrix n n R) 0 (-(A * E⁻¹)) (1 : Matrix m m R) *
      fromBlocks 1 0 (A * E⁻¹) 1 = 1 := by simp [fromBlocks_multiply]
  have hD : fromBlocks E⁻¹ 0 0 (-(A * E⁻¹ * Aᵀ)⁻¹) * fromBlocks E 0 0 (-(A * E⁻¹ * Aᵀ)) = 1 := by
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, neg_zero, isUnit_inv_mul hE, isUnit_inv_mul hS, fromBlocks_one]
  have hU : fromBlocks (1 : Matrix n n R) (-(E⁻¹ * Aᵀ)) 0 (1 : Matrix m m R) *
      fromBlocks 1 (E⁻¹ * Aᵀ) 0 1 = 1 := by simp [fromBlocks_multiply]
  calc _ = fromBlocks 1 (-(E⁻¹ * Aᵀ)) 0 1 * (fromBlocks E⁻¹ 0 0 (-(A * E⁻¹ * Aᵀ)⁻¹) *
            ((fromBlocks 1 0 (-(A * E⁻¹)) 1 * fromBlocks 1 0 (A * E⁻¹) 1) *
              fromBlocks E 0 0 (-(A * E⁻¹ * Aᵀ)))) * fromBlocks 1 (E⁻¹ * Aᵀ) 0 1 := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hL, Matrix.one_mul, hD, Matrix.mul_one, hU]

/-- Block LDU factorization of `saddlePointMatrix H A` when `H` is invertible. -/
theorem saddlePointMatrix_eq_ldu {H : Matrix n n R} (A : Matrix m n R) (hH : IsUnit H) :
    saddlePointMatrix H A = fromBlocks 1 0 (-(A * H⁻¹)) 1 *
      fromBlocks (-H) 0 0 (A * H⁻¹ * Aᵀ) * fromBlocks 1 (-(H⁻¹ * Aᵀ)) 0 1 := by
  have h := fromBlocks_zero₂₂_eq_ldu A hH.neg
  rwa [nonsing_inv_neg_of_isUnit hH, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
    ← saddlePointMatrix_def] at h

/-- Explicit $2 \times 2$ block inverse of `saddlePointMatrix H A` when `H` and `A * H⁻¹ * Aᵀ`
are invertible. -/
theorem saddlePointMatrix_inv_eq {H : Matrix n n R} {A : Matrix m n R}
    (hH : IsUnit H) (hF : IsUnit (A * H⁻¹ * Aᵀ)) :
    (saddlePointMatrix H A)⁻¹ =
      fromBlocks (-H⁻¹ + H⁻¹ * Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A * H⁻¹)
        (H⁻¹ * Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹) ((A * H⁻¹ * Aᵀ)⁻¹ * A * H⁻¹) (A * H⁻¹ * Aᵀ)⁻¹ := by
  have hS : IsUnit (A * (-H)⁻¹ * Aᵀ) := by
    rw [nonsing_inv_neg_of_isUnit hH, Matrix.mul_neg, Matrix.neg_mul]; exact hF.neg
  have hinv := fromBlocks_zero₂₂_inv_eq_factor hH.neg hS
  rw [← saddlePointMatrix_def, nonsing_inv_neg_of_isUnit hH, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.neg_mul, nonsing_inv_neg_of_isUnit hF, neg_neg, neg_neg, neg_neg,
    fromBlocks_multiply, fromBlocks_multiply] at hinv
  simpa only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_assoc] using hinv

/-- Determinant factorization of `saddlePointMatrix H A` when `H` is invertible. -/
theorem det_saddlePointMatrix {H : Matrix n n R} (A : Matrix m n R) (hH : IsUnit H) :
    (saddlePointMatrix H A).det = (-H).det * (A * H⁻¹ * Aᵀ).det := by
  rw [saddlePointMatrix_eq_ldu A hH, det_mul, det_mul, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, det_one, one_mul, one_mul, mul_one]

/-- `saddlePointMatrix H A` is invertible whenever both `H` and `A * H⁻¹ * Aᵀ` are invertible. -/
theorem isUnit_saddlePointMatrix_of_isUnit {H : Matrix n n R} {A : Matrix m n R}
    (hH : IsUnit H) (hF : IsUnit (A * H⁻¹ * Aᵀ)) : IsUnit (saddlePointMatrix H A) := by
  rw [saddlePointMatrix_eq_ldu A hH]
  exact ((isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩).mul
    (isUnit_fromBlocks_zero₁₂.mpr ⟨hH.neg, hF⟩)).mul
    (isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩)

end SaddlePointLDU

section FullRowRankCard

/-- Over any field, a full-row-rank matrix has at most as many rows as columns. -/
theorem HasFullRowRank.card_le {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    {A : Matrix m n K} (hA : A.HasFullRowRank) : Fintype.card m ≤ Fintype.card n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [LinearMap.range_eq_top.mpr ((hasFullRowRank_def A).mp hA), finrank_top,
    Module.finrank_pi, Module.finrank_pi] at hrn
  omega

end FullRowRankCard

section SaddlePointRealInertia
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Over `ℝ`, `saddlePointMatrix H A` is invertible whenever `H.PosDef` and `A.HasFullRowRank`. -/
theorem isUnit_saddlePointMatrix_of_posDef [DecidableEq n] [DecidableEq m]
    {H : Matrix n n ℝ} {A : Matrix m n ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank) :
    IsUnit (saddlePointMatrix H A) :=
  isUnit_saddlePointMatrix_of_isUnit hH.isUnit (hA.posDef_mul_inv_mul_transpose hH).isUnit

private lemma saddlePointMatrix_congr_blockDiag [DecidableEq n] [DecidableEq m]
    {H : Matrix n n ℝ} (hH : H.PosDef) (A : Matrix m n ℝ) :
    saddlePointMatrix H A =
      blockLowerShear (-(A * H⁻¹)) * fromBlocks (-H) 0 0 (A * H⁻¹ * Aᵀ) *
        (blockLowerShear (-(A * H⁻¹)))ᴴ := by
  rw [conjTranspose_eq_transpose_of_trivial, transpose_blockLowerShear, blockUpperShear_def,
    transpose_neg, transpose_mul, hH.inv.isHermitian.isSymm.eq, blockLowerShear_def]
  exact saddlePointMatrix_eq_ldu A hH.isUnit

/-- **Exact Haynsworth positive inertia**: `posInertia (saddlePointMatrix H A) = Fintype.card m`. -/
theorem posInertia_saddlePointMatrix {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    (isHermitian_saddlePointMatrix hH.isHermitian A).posInertia = Fintype.card m := by
  classical
  have hF : (A * H⁻¹ * Aᵀ).PosDef := hA.posDef_mul_inv_mul_transpose hH
  have hD := hH.isHermitian.neg.fromBlocks conjTranspose_zero hF.isHermitian
  have hL : IsUnit (blockLowerShear (-(A * H⁻¹))).det := by
    rw [det_blockLowerShear]; exact isUnit_one
  rw [posInertia_congr_eq (saddlePointMatrix_congr_blockDiag hH A)
      (isHermitian_saddlePointMatrix hH.isHermitian A) (isHermitian_mul_mul_conjTranspose _ hD),
    hD.posInertia_congr hL,
    IsHermitian.posInertia_fromBlocks_zero hH.isHermitian.neg hF.isHermitian,
    hH.isHermitian.posInertia_neg, hH.posSemidef.negInertia_eq_zero, zero_add,
    posDef_posInertia_eq_card hF]

/-- **Exact Haynsworth negative inertia**: `negInertia (saddlePointMatrix H A) = Fintype.card n`. -/
theorem negInertia_saddlePointMatrix {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    (isHermitian_saddlePointMatrix hH.isHermitian A).negInertia = Fintype.card n := by
  classical
  have hF : (A * H⁻¹ * Aᵀ).PosDef := hA.posDef_mul_inv_mul_transpose hH
  have hD := hH.isHermitian.neg.fromBlocks conjTranspose_zero hF.isHermitian
  have hL : IsUnit (blockLowerShear (-(A * H⁻¹))).det := by
    rw [det_blockLowerShear]; exact isUnit_one
  rw [IsHermitian.negInertia_congr_eq (saddlePointMatrix_congr_blockDiag hH A)
      (isHermitian_saddlePointMatrix hH.isHermitian A) (isHermitian_mul_mul_conjTranspose _ hD),
    hD.negInertia_congr hL,
    IsHermitian.negInertia_fromBlocks_zero hH.isHermitian.neg hF.isHermitian,
    hH.isHermitian.negInertia_neg, hF.posSemidef.negInertia_eq_zero, add_zero,
    posDef_posInertia_eq_card hH]

/-- When `H.PosDef` and `A.HasFullRowRank`, `saddlePointMatrix H A` has nullity `0`. -/
theorem nullity_saddlePointMatrix {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) : (saddlePointMatrix H A).nullity = 0 := by
  classical
  exact ((saddlePointMatrix H A).nullity_eq_zero_iff_det_ne_zero).mpr
    (isUnit_iff_ne_zero.mp ((saddlePointMatrix H A).isUnit_iff_isUnit_det.mp
      (isUnit_saddlePointMatrix_of_posDef hH hA)))

/-- **Exact Haynsworth signature**: `signature (saddlePointMatrix H A) = |m| - |n|`. -/
theorem signature_saddlePointMatrix {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    Matrix.signature (saddlePointMatrix H A) = (Fintype.card m : ℤ) - (Fintype.card n : ℤ) := by
  classical
  have hF : (A * H⁻¹ * Aᵀ).PosDef := hA.posDef_mul_inv_mul_transpose hH
  have hsig := signature_fromBlocks_of_isUnit₁₁ Aᵀ (0 : Matrix m m ℝ)
    hH.isHermitian.isSymm.neg hH.isUnit.neg
  rw [transpose_transpose, ← saddlePointMatrix_def, nonsing_inv_neg_of_isUnit hH.isUnit,
    Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, zero_add, signature_neg,
    posDef_signature_eq_card hH, posDef_signature_eq_card hF] at hsig
  linarith

end SaddlePointRealInertia

/-! ### 2. Schur-Projected Hessian: Projection Identities, PSD Structure, and Exact Rank -/

section SchurProjHessian
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The Schur-projected Hessian `Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A`. -/
noncomputable def schurProjHessian {R : Type*} [CommRing R]
    (H : Matrix n n R) (A : Matrix m n R) : Matrix n n R := Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A

/-- Definitional unfolding of `Matrix.schurProjHessian`. -/
theorem schurProjHessian_def {R : Type*} [CommRing R] (H : Matrix n n R) (A : Matrix m n R) :
    schurProjHessian H A = Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A := by rfl

@[simp, grind =] theorem schurProjHessian_zero_right {R : Type*} [CommRing R] (H : Matrix n n R) :
    schurProjHessian H (0 : Matrix m n R) = 0 := by simp [schurProjHessian_def]

/-- When `m` is empty, the Schur-projected Hessian vanishes identically. -/
@[simp, grind =] theorem schurProjHessian_of_isEmpty [IsEmpty m] {R : Type*} [CommRing R]
    (H : Matrix n n R) (A : Matrix m n R) : schurProjHessian H A = 0 := by
  ext i j; simp [schurProjHessian_def, Matrix.mul_apply]

/-- Over a commutative ring, if `H` is symmetric then `schurProjHessian H A` is symmetric. -/
theorem isSymm_schurProjHessian {R : Type*} [CommRing R] {H : Matrix n n R} (hH : H.IsSymm)
    (A : Matrix m n R) : (schurProjHessian H A).IsSymm := by
  rw [Matrix.IsSymm, schurProjHessian_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, hH.eq, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Over `ℝ`, when `H.PosDef` and `A.HasFullRowRank`, `schurProjHessian H A` is PSD. -/
theorem posSemidef_schurProjHessian {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) : (schurProjHessian H A).PosSemidef := by
  rw [schurProjHessian_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hA.posDef_mul_inv_mul_transpose hH).inv.posSemidef.conjTranspose_mul_mul_same A

/-- Right-action identity `schurProjHessian H A * (H⁻¹ * Aᵀ) = Aᵀ`. -/
theorem schurProjHessian_mul_inv_mul_transpose {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) : schurProjHessian H A * (H⁻¹ * Aᵀ) = Aᵀ := by
  rw [schurProjHessian_def]
  calc Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A * (H⁻¹ * Aᵀ)
      = Aᵀ * ((A * H⁻¹ * Aᵀ)⁻¹ * (A * H⁻¹ * Aᵀ)) := by simp only [Matrix.mul_assoc]
    _ = Aᵀ := by rw [isUnit_inv_mul (hA.posDef_mul_inv_mul_transpose hH).isUnit, Matrix.mul_one]

/-- `H⁻¹`-idempotence of `schurProjHessian H A`: `H̄ * H⁻¹ * H̄ = H̄`. -/
theorem schurProjHessian_mul_inv_mul_self {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    schurProjHessian H A * H⁻¹ * schurProjHessian H A = schurProjHessian H A := by
  calc schurProjHessian H A * H⁻¹ * schurProjHessian H A
      = (schurProjHessian H A * (H⁻¹ * Aᵀ)) * (A * H⁻¹ * Aᵀ)⁻¹ * A := by
        rw [schurProjHessian_def]; simp only [Matrix.mul_assoc]
    _ = schurProjHessian H A := by
        rw [schurProjHessian_mul_inv_mul_transpose hH hA, schurProjHessian_def]

/-- Complementary `H⁻¹`-idempotence: `(H - H̄) * H⁻¹ * (H - H̄) = H - H̄`. -/
theorem sub_schurProjHessian_mul_inv_mul_self {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    (H - schurProjHessian H A) * H⁻¹ * (H - schurProjHessian H A) = H - schurProjHessian H A := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    isUnit_mul_inv hH.isUnit, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_assoc (schurProjHessian H A), isUnit_inv_mul hH.isUnit, Matrix.mul_one,
    schurProjHessian_mul_inv_mul_self hH hA, sub_self, sub_zero]

/-- Positive semidefiniteness of `H - schurProjHessian H A`. -/
theorem posSemidef_sub_schurProjHessian {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) : (H - schurProjHessian H A).PosSemidef := by
  have hsym := hH.isHermitian.isSymm.sub (isSymm_schurProjHessian hH.isHermitian.isSymm A)
  rw [← sub_schurProjHessian_mul_inv_mul_self hH hA,
    show (H - schurProjHessian H A) * H⁻¹ * (H - schurProjHessian H A) =
      (H - schurProjHessian H A)ᴴ * H⁻¹ * (H - schurProjHessian H A) by
      rw [conjTranspose_eq_transpose_of_trivial, hsym.eq]]
  exact hH.inv.posSemidef.conjTranspose_mul_mul_same (H - schurProjHessian H A)

/-- Congruence identity for the `(1, 1)` block of `(saddlePointMatrix H A)⁻¹`. -/
theorem inv_sub_inv_mul_schurProj_eq {H : Matrix n n ℝ} {A : Matrix m n ℝ} (hH : H.PosDef) :
    H⁻¹ - H⁻¹ * Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A * H⁻¹ = H⁻¹ * (H - schurProjHessian H A) * H⁻¹ := by
  rw [schurProjHessian_def, Matrix.mul_sub, Matrix.sub_mul, isUnit_inv_mul hH.isUnit,
    Matrix.one_mul]; simp only [Matrix.mul_assoc]

/-- Positive semidefiniteness of `H⁻¹ * (H - schurProjHessian H A) * H⁻¹`. -/
theorem posSemidef_inv_mul_sub_schurProjHessian_mul_inv {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    (H⁻¹ * (H - schurProjHessian H A) * H⁻¹).PosSemidef := by
  rw [show H⁻¹ * (H - schurProjHessian H A) * H⁻¹ = (H⁻¹)ᴴ * (H - schurProjHessian H A) * H⁻¹ by
    rw [conjTranspose_eq_transpose_of_trivial, hH.inv.isHermitian.isSymm.eq]]
  exact (posSemidef_sub_schurProjHessian hH hA).conjTranspose_mul_mul_same H⁻¹

omit [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- Over any field, congruence `C * M * Cᵀ` by a full-column-rank matrix `C` preserves rank. -/
theorem rank_mul_mul_transpose_eq_of_injective {K : Type*} [Field K] {C : Matrix m n K}
    (M : Matrix n n K) (hC : Function.Injective C.mulVec) :
    (C * M * Cᵀ).rank = M.rank := by
  classical
  have hrow : Submodule.span K (Set.range C.row) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let v : n → K := fun j ↦ f (Pi.single j 1)
    have hfv : ∀ x : n → K, f x = dotProduct x v := fun x ↦ by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Pi.single j (x j) = x j • Pi.single j 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    have hv0 : v = 0 := hC <| by
      ext i
      have hi : C.row i ∈ LinearMap.ker f := hle (Submodule.subset_span ⟨i, rfl⟩)
      have h0 : C.row i ⬝ᵥ v = 0 := by simpa [hfv] using LinearMap.mem_ker.mp hi
      rw [mulVec_zero]
      exact h0
    exact hf0 <| LinearMap.ext fun x ↦ by simp [hfv, hv0]
  have hcol : Set.range (C * M * Cᵀ).col = (C.mulVecLin.comp M.mulVecLin) '' Set.range C.row := by
    rw [← Set.range_comp]
    congr 1; ext j i
    change (C * M * Cᵀ) i j = (C *ᵥ (M *ᵥ C.row j)) i
    rw [mulVec_mulVec, Matrix.mul_apply]
    rfl
  rw [← finrank_span_range_col (C * M * Cᵀ), hcol, ← Submodule.map_span, hrow,
    Submodule.map_top, LinearMap.range_comp,
    ← (Submodule.equivMapOfInjective C.mulVecLin hC _).finrank_eq, finrank_range_mulVecLin]

/-- Rank upper bound `(schurProjHessian H A).rank ≤ Fintype.card m` over any field. -/
theorem rank_schurProjHessian_le {K : Type*} [Field K] (H : Matrix n n K) (A : Matrix m n K) :
    (schurProjHessian H A).rank ≤ Fintype.card m := by
  rw [schurProjHessian_def]; exact (rank_mul_le_right _ A).trans A.rank_le_card_height

/-- Exact rank of the Schur-projected Hessian: `(schurProjHessian H A).rank = Fintype.card m`. -/
theorem rank_schurProjHessian_eq {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) : (schurProjHessian H A).rank = Fintype.card m := by
  have hF : (A * H⁻¹ * Aᵀ).PosDef := hA.posDef_mul_inv_mul_transpose hH
  rw [schurProjHessian_def,
    show Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A = Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * (Aᵀ)ᵀ by rw [transpose_transpose],
    rank_mul_mul_transpose_eq_of_injective _ hA.transpose_mulVec_injective,
    rank_of_isUnit _ hF.inv.isUnit]

/-- Exact kernel characterization: `ker (H - schurProjHessian H A) = range (H⁻¹ * Aᵀ)`. -/
theorem ker_sub_schurProjHessian_eq_range_inv_mul_transpose {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    LinearMap.ker (H - schurProjHessian H A).mulVecLin =
      LinearMap.range (H⁻¹ * Aᵀ).mulVecLin := by
  ext v; simp only [LinearMap.mem_ker, LinearMap.mem_range, mulVecLin_apply]; constructor
  · intro hv
    refine ⟨(A * H⁻¹ * Aᵀ)⁻¹ *ᵥ (A *ᵥ v), ?_⟩
    have hmul := congrArg (H⁻¹ *ᵥ ·) (sub_eq_zero.mp (by rwa [sub_mulVec] at hv))
    rw [mulVec_mulVec, isUnit_inv_mul hH.isUnit, one_mulVec, schurProjHessian_def] at hmul
    simpa only [mulVec_mulVec, Matrix.mul_assoc] using hmul.symm
  · rintro ⟨y, rfl⟩
    rw [mulVec_mulVec, Matrix.sub_mul, ← Matrix.mul_assoc H, isUnit_mul_inv hH.isUnit,
      Matrix.one_mul, schurProjHessian_mul_inv_mul_transpose hH hA, sub_self, zero_mulVec]

/-- Exact kernel dimension of `H - schurProjHessian H A`: equals `Fintype.card m`. -/
theorem finrank_ker_sub_schurProjHessian_eq {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    Module.finrank ℝ (LinearMap.ker (H - schurProjHessian H A).mulVecLin) = Fintype.card m := by
  rw [ker_sub_schurProjHessian_eq_range_inv_mul_transpose hH hA, finrank_range_mulVecLin]
  rw [rank_mul_eq_right_of_isUnit_det H⁻¹ Aᵀ ((isUnit_iff_isUnit_det _).mp hH.inv.isUnit)]
  exact (rank_eq_card_iff_mulVec_injective Aᵀ).mpr hA.transpose_mulVec_injective

/-- Exact rank of `H - schurProjHessian H A`: equals `Fintype.card n - Fintype.card m`. -/
theorem rank_sub_schurProjHessian_eq {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    (H - schurProjHessian H A).rank = Fintype.card n - Fintype.card m := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (H - schurProjHessian H A).mulVecLin
  rw [finrank_range_mulVecLin, finrank_ker_sub_schurProjHessian_eq hH hA, Module.finrank_pi] at hrn
  omega

/-- Rank upper bound `(H - schurProjHessian H A).rank ≤ Fintype.card n - Fintype.card m`. -/
theorem rank_sub_schurProjHessian_le {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    (H - schurProjHessian H A).rank ≤ Fintype.card n - Fintype.card m :=
  (rank_sub_schurProjHessian_eq hH hA).le

/-- When `H` is positive definite, `A` has full row rank, and `Fintype.card m = Fintype.card n`,
the Schur-projected Hessian equals `H` identically. -/
theorem schurProjHessian_eq_self_of_card_eq {H : Matrix n n ℝ} {A : Matrix m n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) (hcard : Fintype.card m = Fintype.card n) :
    schurProjHessian H A = H := by
  have hker : LinearMap.ker (H - schurProjHessian H A).mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_ker_sub_schurProjHessian_eq hH hA).trans (hcard.trans (Module.finrank_pi ℝ).symm))
  have hzero : H - schurProjHessian H A = 0 := by
    ext i j
    have hj : (H - schurProjHessian H A) *ᵥ Pi.single j 1 = 0 :=
      LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top)
    simpa [mulVec_single, mul_one] using congrFun hj i
  exact (sub_eq_zero.mp hzero).symm

end SchurProjHessian

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 2` / `Fin 1` verifying the explicit inverse and
Haynsworth inertia of `saddlePointMatrix` and exact ranks of `schurProjHessian` and its residual. -/
theorem exists_saddlePoint_schurProj_fin_two_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ) (hH : H.PosDef),
      A.HasFullRowRank ∧
      (saddlePointMatrix H A)⁻¹ =
        fromBlocks (-H⁻¹ + H⁻¹ * Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A * H⁻¹)
          (H⁻¹ * Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹) ((A * H⁻¹ * Aᵀ)⁻¹ * A * H⁻¹) (A * H⁻¹ * Aᵀ)⁻¹ ∧
      (isHermitian_saddlePointMatrix hH.isHermitian A).posInertia = 1 ∧
      (isHermitian_saddlePointMatrix hH.isHermitian A).negInertia = 2 ∧
      (saddlePointMatrix H A).nullity = 0 ∧
      Matrix.signature (saddlePointMatrix H A) = -1 ∧
      (schurProjHessian H A).rank = 1 ∧
      (H - schurProjHessian H A).rank = 1 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hH : H.PosDef := PosDef.one
  have hA : A.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨fun j ↦ if j = 0 then y 0 else 0, by ext i; fin_cases i; simp [A, mulVec, dotProduct]⟩
  exact ⟨H, A, hH, hA,
    saddlePointMatrix_inv_eq hH.isUnit (hA.posDef_mul_inv_mul_transpose hH).isUnit,
    by simpa using posInertia_saddlePointMatrix hH hA,
    by simpa using negInertia_saddlePointMatrix hH hA,
    nullity_saddlePointMatrix hH hA,
    by simpa using signature_saddlePointMatrix hH hA,
    by simpa using rank_schurProjHessian_eq hH hA,
    by simpa using rank_sub_schurProjHessian_eq hH hA⟩

/-- Sharpness negative witness on `Fin 2` / `Fin 1`: dropping full row rank (`A = 0`) makes
`saddlePointMatrix H A` singular even when `H.PosDef`. -/
theorem exists_not_isUnit_saddlePointMatrix_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ),
      H.PosDef ∧ ¬ A.HasFullRowRank ∧ ¬ IsUnit (saddlePointMatrix H A) := by
  refine ⟨1, 0, PosDef.one, fun hA ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hA.surjective_mulVec (fun _ ↦ (1 : ℝ))
    have h0 := congrFun hx 0; simp at h0
  · have hdet := (saddlePointMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 1) (Fin 2) ℝ)).isUnit_iff_isUnit_det.mp hu
    rw [det_saddlePointMatrix 0 isUnit_one] at hdet; simp at hdet

end Witnesses

end Matrix
