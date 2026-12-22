module

public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Randomized Cholesky QR and Distributed Block-Row Orthogonalization

For real matrices, this module develops:
- **Gated thin QR factorization (`PaperLib.Matrix.thinQR`)**: canonical choice of `(Q₁, R₁)` for
  `A : Matrix (Fin m) (Fin n) ℝ` (`n ≤ m`) with `Q₁.IsUnitaryCols`, `R₁.IsUpperTriangular`,
  `0 ≤ R₁ j j`, `Q₁ * R₁ = A`, strict diagonal positivity and invertibility when `A.rank = n`,
  and positive-diagonal uniqueness (`PaperLib.Matrix.thinQR_eq_of_factorization`).
- **Gated upper-triangular Cholesky factorization (`PaperLib.Matrix.choleskyUpper`)**: transpose
  of the minimal Cholesky factor `hH.minimalCholeskyᵀ` for `hH : H.PosSemidef`, with upper
  triangularity, nonnegative diagonal, Gram reconstruction
  `(choleskyUpper hH)ᵀ * choleskyUpper hH = H`, and diagonal positivity and invertibility when
  `H.PosDef`.
- **Randomized Cholesky QR (`PaperLib.Matrix.randomizedCholeskyQR`)**: two-stage preconditioned
  Cholesky QR procedure `Pbar = (P * R₁⁻¹) * R₂⁻¹` using a sketch `S : Matrix (Fin k) (Fin m) ℝ`
  (`r ≤ k`), proving column orthonormality (`PaperLib.Matrix.isUnitaryCols_randomizedCholeskyQR`)
  and exact agreement with thin QR (`PaperLib.Matrix.randomizedCholeskyQR_eq_thinQR_Q`) whenever
  `(S * P).mulVec` is injective, entrywise equivalence with two-pass distributed block-row
  all-reduce orthogonalization (`PaperLib.Matrix.randomizedCholeskyQR_blockRow_eq`), and explicit
  full-rank and rank-deficient witnesses.

## Main definitions

- `PaperLib.Matrix.thinQR`
- `PaperLib.Matrix.choleskyUpper`
- `PaperLib.Matrix.randomizedCholeskyQR`

## Main results

- `PaperLib.Matrix.thinQR_def`, `PaperLib.Matrix.thinQR_Q_isUnitaryCols`,
  `PaperLib.Matrix.thinQR_R_isUpperTriangular`, `PaperLib.Matrix.thinQR_R_diag_nonneg`,
  `PaperLib.Matrix.thinQR_mul`, `PaperLib.Matrix.thinQR_R_diag_pos`,
  `PaperLib.Matrix.thinQR_R_isUnit`, `PaperLib.Matrix.thinQR_eq_of_factorization`.
- `PaperLib.Matrix.choleskyUpper_def`, `PaperLib.Matrix.choleskyUpper_isUpperTriangular`,
  `PaperLib.Matrix.choleskyUpper_diag_nonneg`, `PaperLib.Matrix.transpose_choleskyUpper_mul_self`,
  `PaperLib.Matrix.choleskyUpper_diag_pos_of_posDef`,
  `PaperLib.Matrix.choleskyUpper_isUnit_of_posDef`, `PaperLib.Matrix.choleskyUpper_congr`.
- `PaperLib.Matrix.randomizedCholeskyQR_def`, `PaperLib.Matrix.randomizedCholeskyQR_congr`,
  `PaperLib.Matrix.isUnitaryCols_randomizedCholeskyQR`,
  `PaperLib.Matrix.randomizedCholeskyQR_eq_thinQR_Q`,
  `PaperLib.Matrix.randomizedCholeskyQR_blockRow_eq`,
  `PaperLib.Matrix.randomizedCholeskyQR_fin_three_by_two_eq`,
  `PaperLib.Matrix.exists_randomizedCholeskyQR_not_isUnitaryCols_of_rankDeficient`.

## References

- Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins
  University Press, Baltimore, MD, 2013 (`doi:10.56021/9781421407944`).
- Lloyd N. Trefethen and David Bau III, *Numerical Linear Algebra*, Society for Industrial and
  Applied Mathematics (SIAM), Philadelphia, PA, 1997 (`doi:10.1137/1.9780898719574`).
- Takeshi Fukaya, Ramaseshan Kannan, Yuji Nakatsukasa, Yusaku Yamamoto, and Yuka Yanagisawa,
  *Shifted Cholesky QR for Computing the QR Factorization of Ill-Conditioned Matrices*, SIAM J.
  Sci. Comput. (2020) (`doi:10.1137/18m1218212`, `arXiv:1809.11085`).
- Nathan Halko, Per-Gunnar Martinsson, and Joel A. Tropp, *Finding Structure with Randomness:
  Probabilistic Algorithms for Constructing Approximate Matrix Decompositions*, SIAM Rev. (2011)
  (`doi:10.1137/090771806`, `arXiv:0909.4061`).
* Kwangjun Ahn, Byron Xu, Natalie Abreu, Ying Fan, Gagik Magakyan, et al., *Dion: Distributed
  Orthonormalized Updates*, arXiv:2504.05295 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix ComplexOrder

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Gated Thin QR Factorization API -/

section ThinQR

private lemma isUnit_of_isUpperTriangular_of_diag_pos {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (hdiag : ∀ j : Fin n, 0 < R j j) : IsUnit R := by
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular hR, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hdiag j).ne'

/-- Canonical thin QR factorization `(Q₁, R₁)` of a real `m × n` matrix `A` with `n ≤ m`,
satisfying `Q₁.IsUnitaryCols`, `R₁.IsUpperTriangular`, `∀ j, 0 ≤ R₁ j j`, and `Q₁ * R₁ = A`. -/
noncomputable def thinQR {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  ((exists_thin_qr_factorization hmn A).choose,
    (exists_thin_qr_factorization hmn A).choose_spec.choose)

/-- Definitional unfolding of `PaperLib.Matrix.thinQR`. -/
theorem thinQR_def {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    thinQR hmn A = ((exists_thin_qr_factorization hmn A).choose,
      (exists_thin_qr_factorization hmn A).choose_spec.choose) := by rfl

/-- The left factor `(thinQR hmn A).1` has orthonormal columns (`Q₁ᴴ * Q₁ = 1`). -/
theorem thinQR_Q_isUnitaryCols {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    (thinQR hmn A).1.IsUnitaryCols :=
  (exists_thin_qr_factorization hmn A).choose_spec.choose_spec.1

/-- The right factor `(thinQR hmn A).2` is upper triangular. -/
theorem thinQR_R_isUpperTriangular {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    (thinQR hmn A).2.IsUpperTriangular :=
  (exists_thin_qr_factorization hmn A).choose_spec.choose_spec.2.1

/-- Every diagonal entry of `(thinQR hmn A).2` is nonnegative. -/
theorem thinQR_R_diag_nonneg {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) : 0 ≤ (thinQR hmn A).2 j j :=
  (exists_thin_qr_factorization hmn A).choose_spec.choose_spec.2.2.1 j

/-- Reconstruction identity `(thinQR hmn A).1 * (thinQR hmn A).2 = A`. -/
@[simp, grind =]
theorem thinQR_mul {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    (thinQR hmn A).1 * (thinQR hmn A).2 = A :=
  (exists_thin_qr_factorization hmn A).choose_spec.choose_spec.2.2.2.1.symm

/-- When `A : Matrix (Fin m) (Fin n) ℝ` has full column rank `n`, every diagonal entry of
`(thinQR hmn A).2` is strictly positive. -/
theorem thinQR_R_diag_pos {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (hrank : A.rank = n) (j : Fin n) : 0 < (thinQR hmn A).2 j j :=
  (exists_thin_qr_factorization hmn A).choose_spec.choose_spec.2.2.2.2 hrank j

/-- When `A : Matrix (Fin m) (Fin n) ℝ` has full column rank `n`, the upper-triangular factor
`(thinQR hmn A).2` is invertible (`IsUnit`). -/
theorem thinQR_R_isUnit {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (hrank : A.rank = n) : IsUnit (thinQR hmn A).2 :=
  isUnit_of_isUpperTriangular_of_diag_pos
    (thinQR_R_isUpperTriangular hmn A) (thinQR_R_diag_pos hmn A hrank)

/-- Uniqueness of positive-diagonal thin QR factorization: if `A = Q₁ * R₁` with `Q₁` having
unitary columns and `R₁` upper triangular with strictly positive diagonal, then
`thinQR hmn A = (Q₁, R₁)`. -/
theorem thinQR_eq_of_factorization {m n : ℕ} (hmn : n ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {R₁ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : R₁.IsUpperTriangular)
    (hR₁_pos : ∀ j : Fin n, 0 < R₁ j j) (hA : A = Q₁ * R₁) :
    thinQR hmn A = (Q₁, R₁) := by
  have hrank : A.rank = n := by
    have hdet : IsUnit R₁.det :=
      (isUnit_iff_isUnit_det R₁).mp (isUnit_of_isUpperTriangular_of_diag_pos hR₁ hR₁_pos)
    let _ : Invertible R₁ := invertibleOfIsUnitDet R₁ hdet
    have hQ_eq : Q₁ = A * R₁⁻¹ := by
      rw [hA, Matrix.mul_assoc, mul_nonsing_inv R₁ hdet, Matrix.mul_one]
    have hle1 : n ≤ A.rank := by
      calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
        _ = Q₁.rank := hQ₁.rank_eq_card.symm
        _ = (A * R₁⁻¹).rank := by rw [hQ_eq]
        _ ≤ A.rank := (rank_mul_le A R₁⁻¹).trans (min_le_left _ _)
    have hle2 : A.rank ≤ n := by simpa using A.rank_le_card_width
    omega
  obtain ⟨hQ_eq, hR_eq⟩ := thin_qr_unique
    (thinQR_Q_isUnitaryCols hmn A) (thinQR_R_isUpperTriangular hmn A)
    (thinQR_R_diag_pos hmn A hrank) (thinQR_mul hmn A).symm
    hQ₁ hR₁ hR₁_pos hA
  exact Prod.ext hQ_eq hR_eq

end ThinQR

/-! ### 2. Gated Upper-Triangular Cholesky Factorization API -/

section CholeskyUpper

/-- Canonical upper-triangular Cholesky factor `R₂ = hH.minimalCholeskyᵀ` of a real positive
semidefinite matrix `H : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def choleskyUpper {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) :
    Matrix (Fin n) (Fin n) ℝ :=
  hH.minimalCholeskyᵀ

/-- Definitional unfolding of `PaperLib.Matrix.choleskyUpper`. -/
theorem choleskyUpper_def {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) :
    choleskyUpper hH = hH.minimalCholeskyᵀ := by rfl

/-- The upper-triangular Cholesky factor `choleskyUpper hH` is upper triangular. -/
theorem choleskyUpper_isUpperTriangular {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : (choleskyUpper hH).IsUpperTriangular :=
  fun _ _ hij ↦ (PosSemidef.minimalCholesky_isMinimal hH).isLowerTriangular hij

/-- Every diagonal entry of `choleskyUpper hH` is nonnegative. -/
theorem choleskyUpper_diag_nonneg {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (j : Fin n) : 0 ≤ choleskyUpper hH j j :=
  (PosSemidef.minimalCholesky_isMinimal hH).diag_nonneg j

/-- Gram reconstruction identity `(choleskyUpper hH)ᵀ * choleskyUpper hH = H`. -/
@[simp, grind =]
theorem transpose_choleskyUpper_mul_self {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : (choleskyUpper hH)ᵀ * choleskyUpper hH = H := by
  rw [choleskyUpper_def, transpose_transpose, PosSemidef.minimalCholesky_mul_transpose hH]

/-- When `H` is positive definite, every diagonal entry of `choleskyUpper hH.posSemidef` is
strictly positive. -/
theorem choleskyUpper_diag_pos_of_posDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (j : Fin n) : 0 < choleskyUpper hH.posSemidef j j :=
  (PosSemidef.minimalCholesky_isPosDiag_of_posDef hH).diag_pos j

/-- When `H` is positive definite, `choleskyUpper hH.posSemidef` is invertible (`IsUnit`). -/
theorem choleskyUpper_isUnit_of_posDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) : IsUnit (choleskyUpper hH.posSemidef) :=
  isUnit_of_isUpperTriangular_of_diag_pos
    (choleskyUpper_isUpperTriangular hH.posSemidef) (choleskyUpper_diag_pos_of_posDef hH)

/-- Proof-irrelevance congruence for `PaperLib.Matrix.choleskyUpper` across equal positive
semidefinite matrices. -/
theorem choleskyUpper_congr {n : ℕ} {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ}
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef) (h : H₁ = H₂) :
    choleskyUpper hH₁ = choleskyUpper hH₂ := by
  subst h; rfl

end CholeskyUpper

/-! ### 3. Randomized Cholesky QR and Distributed Block-Row Equivalence -/

section RandomizedCholeskyQR

/-- Two-stage randomized Cholesky QR orthogonalization of `P : Matrix (Fin m) (Fin r) ℝ` using
sketch matrix `S : Matrix (Fin k) (Fin m) ℝ` (`r ≤ k`):
1. Form `G := S * P`, extract its thin QR upper factor `R₁ := (thinQR hrk G).2`, and precondition
   `B := P * R₁⁻¹`.
2. Form `H := Bᵀ * B`, extract its upper-triangular Cholesky factor `R₂ := choleskyUpper hB`,
   and return `B * R₂⁻¹`. -/
noncomputable def randomizedCholeskyQR {m k r : ℕ} (S : Matrix (Fin k) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (hrk : r ≤ k) : Matrix (Fin m) (Fin r) ℝ :=
  let G := S * P
  let R₁ := (thinQR hrk G).2
  let B := P * R₁⁻¹
  let hB : (Bᵀ * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  let R₂ := choleskyUpper hB
  B * R₂⁻¹

/-- Definitional unfolding of `PaperLib.Matrix.randomizedCholeskyQR`. -/
theorem randomizedCholeskyQR_def {m k r : ℕ} (S : Matrix (Fin k) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (hrk : r ≤ k) :
    randomizedCholeskyQR S P hrk =
      let G := S * P
      let R₁ := (thinQR hrk G).2
      let B := P * R₁⁻¹
      let hB : (Bᵀ * B).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self B
      B * (choleskyUpper hB)⁻¹ := by rfl

/-- Congruence of `PaperLib.Matrix.randomizedCholeskyQR` under equal sketch and input matrices. -/
theorem randomizedCholeskyQR_congr {m k r : ℕ} {S₁ S₂ : Matrix (Fin k) (Fin m) ℝ}
    {P₁ P₂ : Matrix (Fin m) (Fin r) ℝ} (hrk₁ hrk₂ : r ≤ k)
    (hS : S₁ = S₂) (hP : P₁ = P₂) :
    randomizedCholeskyQR S₁ P₁ hrk₁ = randomizedCholeskyQR S₂ P₂ hrk₂ := by
  subst hS hP; rfl

private lemma posDef_transpose_mul_self_of_mulVec_injective {m r : ℕ}
    {B : Matrix (Fin m) (Fin r) ℝ} (hB : Function.Injective B.mulVec) :
    (Bᵀ * B).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self B).isHermitian
  · have hx' : (x : Fin r → ℝ) ≠ 0 := fun h ↦ hx (DFunLike.coe_injective h)
    have hBx : B *ᵥ (x : Fin r → ℝ) ≠ 0 :=
      fun h ↦ hx' (hB (h.trans (mulVec_zero B).symm))
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hBx
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Bᵀ * B) i j * xj) =
        ∑ k : Fin m, (B *ᵥ (x : Fin r → ℝ)) k * (B *ᵥ (x : Fin r → ℝ)) k := by
      calc (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Bᵀ * B) i j * xj)
          = ∑ i : Fin r, ∑ j : Fin r, x i * (∑ k : Fin m, B k i * B k j) * x j := by
              rw [Finsupp.sum_fintype x _
                (fun _ ↦ by simp only [star_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero])]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finsupp.sum_fintype x _ (fun _ ↦ mul_zero _)]
              simp only [star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin m, (B k i * x i) * (B k j * x j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : Fin m, ∑ j : Fin r, ∑ i : Fin r, (B k i * x i) * (B k j * x j) := by
              rw [Finset.sum_comm,
                Finset.sum_congr (rfl : (Finset.univ : Finset (Fin r)) = Finset.univ)
                  fun j _ ↦ Finset.sum_comm,
                Finset.sum_comm]
        _ = ∑ k : Fin m, (B *ᵥ (x : Fin r → ℝ)) k * (B *ᵥ (x : Fin r → ℝ)) k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [hsum]
    exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _)
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩

private lemma posDef_gram_of_mulVec_injective {m k r : ℕ} (S : Matrix (Fin k) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (hrk : r ≤ k)
    (hinj : Function.Injective (S * P).mulVec) :
    let R₁ := (thinQR hrk (S * P)).2
    let B := P * R₁⁻¹
    (Bᵀ * B).PosDef := by
  intro R₁ B
  have hGrank : (S * P).rank = r := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hR₁_det : IsUnit R₁.det :=
    (isUnit_iff_isUnit_det R₁).mp (thinQR_R_isUnit hrk (S * P) hGrank)
  have hP_inj : Function.Injective P.mulVec := fun x y hxy ↦
    hinj (by simp only [← mulVec_mulVec, hxy])
  have hR₁_inv_inj : Function.Injective R₁⁻¹.mulVec := fun x y hxy ↦ by
    have h := congrArg R₁.mulVec hxy
    simpa only [mulVec_mulVec, mul_nonsing_inv R₁ hR₁_det, one_mulVec] using h
  have hB_inj : Function.Injective B.mulVec := fun x y hxy ↦
    hR₁_inv_inj (hP_inj (by simpa only [B, ← mulVec_mulVec] using hxy))
  exact posDef_transpose_mul_self_of_mulVec_injective hB_inj

/-- When `(S * P).mulVec` is injective, the output of `randomizedCholeskyQR S P hrk` has
orthonormal columns (`Qᴴ * Q = 1`). -/
theorem isUnitaryCols_randomizedCholeskyQR {m k r : ℕ} (S : Matrix (Fin k) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (hrk : r ≤ k)
    (hinj : Function.Injective (S * P).mulVec) :
    (randomizedCholeskyQR S P hrk).IsUnitaryCols := by
  have hB_posDef := posDef_gram_of_mulVec_injective S P hrk hinj
  let R₁ := (thinQR hrk (S * P)).2
  let B := P * R₁⁻¹
  let R₂ := choleskyUpper hB_posDef.posSemidef
  have hR₂_det : IsUnit R₂.det :=
    (isUnit_iff_isUnit_det R₂).mp (choleskyUpper_isUnit_of_posDef hB_posDef)
  rw [randomizedCholeskyQR_def, isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
  calc (B * R₂⁻¹)ᵀ * (B * R₂⁻¹)
      = (R₂⁻¹)ᵀ * (Bᵀ * B) * R₂⁻¹ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = (R₂⁻¹)ᵀ * (R₂ᵀ * R₂) * R₂⁻¹ := by rw [transpose_choleskyUpper_mul_self]
    _ = (R₂ * R₂⁻¹)ᵀ * (R₂ * R₂⁻¹) := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv R₂ hR₂_det, transpose_one, Matrix.one_mul]

/-- When `(S * P).mulVec` is injective and `r ≤ m`, `randomizedCholeskyQR S P hrk` coincides
identically with the thin QR orthogonal factor `(thinQR hrm P).1`. -/
theorem randomizedCholeskyQR_eq_thinQR_Q {m k r : ℕ} (S : Matrix (Fin k) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (hrk : r ≤ k) (hrm : r ≤ m)
    (hinj : Function.Injective (S * P).mulVec) :
    randomizedCholeskyQR S P hrk = (thinQR hrm P).1 := by
  have hPbar_orth : (randomizedCholeskyQR S P hrk).IsUnitaryCols :=
    isUnitaryCols_randomizedCholeskyQR S P hrk hinj
  have hGrank : (S * P).rank = r := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let R₁ := (thinQR hrk (S * P)).2
  have hR₁_tri : R₁.IsUpperTriangular := thinQR_R_isUpperTriangular hrk (S * P)
  have hR₁_pos : ∀ j : Fin r, 0 < R₁ j j := thinQR_R_diag_pos hrk (S * P) hGrank
  have hR₁_det : IsUnit R₁.det :=
    (isUnit_iff_isUnit_det R₁).mp (thinQR_R_isUnit hrk (S * P) hGrank)
  have hB_posDef := posDef_gram_of_mulVec_injective S P hrk hinj
  let R₂ := choleskyUpper hB_posDef.posSemidef
  have hR₂_tri : R₂.IsUpperTriangular := choleskyUpper_isUpperTriangular hB_posDef.posSemidef
  have hR₂_pos : ∀ j : Fin r, 0 < R₂ j j := choleskyUpper_diag_pos_of_posDef hB_posDef
  have hR₂_det : IsUnit R₂.det :=
    (isUnit_iff_isUnit_det R₂).mp (choleskyUpper_isUnit_of_posDef hB_posDef)
  have hR_tri : (R₂ * R₁).IsUpperTriangular := hR₂_tri.mul hR₁_tri
  have hR_pos : ∀ j : Fin r, 0 < (R₂ * R₁) j j := fun j ↦ by
    rw [mul_apply_diag_of_isUpperTriangular hR₂_tri hR₁_tri]
    exact mul_pos (hR₂_pos j) (hR₁_pos j)
  have hP_eq : P = randomizedCholeskyQR S P hrk * (R₂ * R₁) := by
    calc P = P * (R₁⁻¹ * R₁) := by rw [nonsing_inv_mul R₁ hR₁_det, Matrix.mul_one]
      _ = (P * R₁⁻¹) * R₁ := by rw [Matrix.mul_assoc]
      _ = (P * R₁⁻¹) * (R₂⁻¹ * R₂) * R₁ := by rw [nonsing_inv_mul R₂ hR₂_det, Matrix.mul_one]
      _ = ((P * R₁⁻¹) * R₂⁻¹) * (R₂ * R₁) := by simp only [Matrix.mul_assoc]
      _ = randomizedCholeskyQR S P hrk * (R₂ * R₁) := rfl
  exact (congrArg Prod.fst (thinQR_eq_of_factorization hrm hPbar_orth hR_tri hR_pos hP_eq)).symm

/-- Entrywise equivalence between centralized `randomizedCholeskyQR S P hrk` and the two-pass
distributed block-row all-reduce procedure across shards `j : J` partitioned via
`eRow : (j : J) × Row j ≃ Fin m`. -/
theorem randomizedCholeskyQR_blockRow_eq {m k r : ℕ} {J : Type*} [Fintype J]
    (Row : J → Type*) [∀ j, Fintype (Row j)]
    (eRow : (j : J) × Row j ≃ Fin m)
    (S : Matrix (Fin k) (Fin m) ℝ) (P : Matrix (Fin m) (Fin r) ℝ) (hrk : r ≤ k)
    (j : J) (u : Row j) (b : Fin r) :
    let S_shard : ∀ j : J, Matrix (Fin k) (Row j) ℝ :=
      fun j ↦ Matrix.of fun a v ↦ S a (eRow ⟨j, v⟩)
    let P_shard : ∀ j : J, Matrix (Row j) (Fin r) ℝ :=
      fun j ↦ Matrix.of fun v c ↦ P (eRow ⟨j, v⟩) c
    let G : Matrix (Fin k) (Fin r) ℝ := ∑ j : J, S_shard j * P_shard j
    let R₁ : Matrix (Fin r) (Fin r) ℝ := (thinQR hrk G).2
    let B_shard : ∀ j : J, Matrix (Row j) (Fin r) ℝ := fun j ↦ P_shard j * R₁⁻¹
    let H : Matrix (Fin r) (Fin r) ℝ := ∑ j : J, (B_shard j)ᵀ * B_shard j
    have hH : H.PosSemidef :=
      Finset.sum_induction (fun j ↦ (B_shard j)ᵀ * B_shard j) (fun M ↦ M.PosSemidef)
        (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero fun j _ ↦ by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.posSemidef_conjTranspose_mul_self (B_shard j)
    let R₂ : Matrix (Fin r) (Fin r) ℝ := choleskyUpper hH
    (B_shard j * R₂⁻¹) u b = randomizedCholeskyQR S P hrk (eRow ⟨j, u⟩) b := by
  intro S_shard P_shard G R₁ B_shard H hH R₂
  have hG_eq : G = S * P := by
    ext a c
    dsimp only [G]
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, S_shard, P_shard, Matrix.of_apply]
    rw [← Fintype.sum_sigma (fun p : (j : J) × Row j ↦ S a (eRow p) * P (eRow p) c)]
    exact Fintype.sum_equiv eRow _ (fun x ↦ S a x * P x c) (fun _ ↦ rfl)
  let R₁_seq := (thinQR hrk (S * P)).2
  have hR₁_eq : R₁ = R₁_seq := congrArg (fun M ↦ (thinQR hrk M).2) hG_eq
  let B := P * R₁_seq⁻¹
  have hB_shard_eq : ∀ (j' : J) (v : Row j') (c : Fin r),
      B_shard j' v c = B (eRow ⟨j', v⟩) c := fun j' v c ↦ by
    simp only [B_shard, B, Matrix.mul_apply, P_shard, Matrix.of_apply, hR₁_eq]
  have hB_psd : (Bᵀ * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hH_eq : H = Bᵀ * B := by
    ext a c
    dsimp only [H]
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hB_shard_eq]
    rw [← Fintype.sum_sigma (fun p : (j : J) × Row j ↦ B (eRow p) a * B (eRow p) c)]
    exact Fintype.sum_equiv eRow _ (fun x ↦ B x a * B x c) (fun _ ↦ rfl)
  have hR₂_eq : R₂ = choleskyUpper hB_psd := choleskyUpper_congr hH hB_psd hH_eq
  rw [randomizedCholeskyQR_def]
  simp only [Matrix.mul_apply, hB_shard_eq, hR₂_eq, B, R₁_seq]

/-- Full-rank non-vacuity witness on `Fin 3 × Fin 2` (`S = 1`, `P` with orthogonal columns of
norms `5` and `2`), establishing column orthonormality of `randomizedCholeskyQR S P hrk`. -/
private theorem exists_randomizedCholeskyQR_orthonormal_witness :
    ∃ (S : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 2) ℝ) (hrk : 2 ≤ 3),
      Function.Injective (S * P).mulVec ∧
        (randomizedCholeskyQR S P hrk).IsUnitaryCols := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := 1
  let P : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3
    | 1, 0 => 4
    | 2, 1 => 2
    | _, _ => 0
  have hinj : Function.Injective (S * P).mulVec := by
    intro x y hxy
    have h0 := congrFun hxy 0
    have h2 := congrFun hxy 2
    simp only [S, Matrix.one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, P,
      Matrix.of_apply] at h0 h2
    ext j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  exact ⟨S, P, by decide, hinj, isUnitaryCols_randomizedCholeskyQR S P (by decide) hinj⟩

/-- Explicit output matrix formula for the `Fin 3 × Fin 2` orthonormal witness
`randomizedCholeskyQR S P hrk`. -/
theorem randomizedCholeskyQR_fin_three_by_two_eq :
    let S : Matrix (Fin 3) (Fin 3) ℝ := 1
    let P : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 3
      | 1, 0 => 4
      | 2, 1 => 2
      | _, _ => 0
    randomizedCholeskyQR S P (by decide : 2 ≤ 3) =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 3 / 5
        | 1, 0 => 4 / 5
        | 2, 1 => 1
        | _, _ => 0 := by
  intro S P
  have hinj : Function.Injective (S * P).mulVec := by
    intro x y hxy
    have h0 := congrFun hxy 0
    have h2 := congrFun hxy 2
    simp only [S, Matrix.one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, P,
      Matrix.of_apply] at h0 h2
    ext j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  rw [randomizedCholeskyQR_eq_thinQR_Q S P (by decide) (by decide) hinj]
  let Q₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 / 5
    | 1, 0 => 4 / 5
    | 2, 1 => 1
    | _, _ => 0
  let R₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 5
    | 1, 1 => 2
    | _, _ => 0
  have hQ₁ : Q₁.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Q₁, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; norm_num
  have hR₁ : R₁.IsUpperTriangular := fun i j hij ↦ by
    change j < i at hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  have hR₁_pos : ∀ j : Fin 2, 0 < R₁ j j := fun j ↦ by
    fin_cases j <;> dsimp [R₁] <;> norm_num
  have hP : P = Q₁ * R₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q₁, R₁, Matrix.mul_apply, Fin.sum_univ_two]
  exact congrArg Prod.fst (thinQR_eq_of_factorization (by decide : 2 ≤ 3) hQ₁ hR₁ hR₁_pos hP)

/-- Rank-deficiency sharpness witness on `Fin 2 × Fin 2`: when `(S * P).mulVec` fails to be
injective, `randomizedCholeskyQR S P hrk` fails `IsUnitaryCols`. -/
theorem exists_randomizedCholeskyQR_not_isUnitaryCols_of_rankDeficient :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (hrk : 2 ≤ 2),
      ¬ Function.Injective (S * P).mulVec ∧
        ¬ (randomizedCholeskyQR S P hrk).IsUnitaryCols := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  refine ⟨S, P, le_rfl, ?_, ?_⟩
  · intro hinj
    have h01 : (S * P) *ᵥ Pi.single 1 (1 : ℝ) = (S * P) *ᵥ 0 := by
      ext i; fin_cases i <;> simp [S, P, mulVec, dotProduct]
    have hne : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := by
      intro h; have h1 := congrFun h 1; simp at h1
    exact hne (hinj h01)
  · intro horth
    let G := S * P
    let R₁ := (thinQR le_rfl G).2
    let B := P * R₁⁻¹
    have hB : (Bᵀ * B).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self B
    let R₂ := choleskyUpper hB
    have hPbar_rank : (randomizedCholeskyQR S P le_rfl).rank = 2 := by
      simpa using horth.rank_eq_card
    have hle_B : (randomizedCholeskyQR S P le_rfl).rank ≤ B.rank := by
      rw [randomizedCholeskyQR_def]
      exact (rank_mul_le B R₂⁻¹).trans (min_le_left _ _)
    have hle_R₁_inv : B.rank ≤ R₁⁻¹.rank := by
      simp [B, P]
    have hR₁_inv_rank : R₁⁻¹.rank = Fintype.card (Fin 2) := by
      have hle2 : R₁⁻¹.rank ≤ 2 := by simpa using R₁⁻¹.rank_le_card_width
      rw [Fintype.card_fin]; omega
    have hR₁_inv_surj : R₁⁻¹.mulVec.Surjective :=
      mulVec_surjective_iff_rank_eq_card.mpr hR₁_inv_rank
    have hR₁_inv_det : R₁⁻¹.det ≠ 0 :=
      ((isUnit_iff_isUnit_det R₁⁻¹).mp (mulVec_surjective_iff_isUnit.mp hR₁_inv_surj)).ne_zero
    have hR₁_det : R₁.det ≠ 0 := by
      intro h0
      rw [det_nonsing_inv, h0, Ring.inverse_zero] at hR₁_inv_det
      exact hR₁_inv_det rfl
    have hG_inj : Function.Injective G.mulVec := by
      have hQ₁_inj : Function.Injective (thinQR le_rfl G).1.mulVec :=
        (thinQR_Q_isUnitaryCols le_rfl G).mulVec_injective
      have hR₁_det_unit : IsUnit R₁.det := isUnit_iff_ne_zero.mpr hR₁_det
      let _ : Invertible R₁ := invertibleOfIsUnitDet R₁ hR₁_det_unit
      have hR₁_inj : Function.Injective R₁.mulVec := fun x y hxy ↦ by
        have h := congrArg R₁⁻¹.mulVec hxy
        simpa only [mulVec_mulVec, nonsing_inv_mul R₁ hR₁_det_unit, one_mulVec] using h
      rw [← thinQR_mul le_rfl G]
      intro x y hxy
      exact hR₁_inj (hQ₁_inj (by simpa only [← mulVec_mulVec] using hxy))
    have h01 : G *ᵥ Pi.single 1 (1 : ℝ) = G *ᵥ 0 := by
      ext i; fin_cases i <;> simp [G, S, P, mulVec, dotProduct]
    have hne : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := by
      intro h; have h1 := congrFun h 1; simp at h1
    exact hne (hG_inj h01)

end RandomizedCholeskyQR

end PaperLib.Matrix
