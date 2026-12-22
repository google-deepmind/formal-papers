module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.TensorProduct.Rank

import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Truncated HOSVD, Sequentially Truncated HOSVD, and Orthonormal Sandwich SVD

Exact Frobenius projector residual formulas and Eckart–Young projector optimality for top-`r` left
singular bases (`Matrix.IsTopLeftSingularBasis`), orthonormal sandwich lifting of compact and
ordered thin SVDs (`Matrix.CompactSVD.liftOrthonormal`), exact orthogonal Tucker characterization
of `Matrix.multilinearRank`, and both truncated HOSVD (`Matrix.hosvd`) and Sequentially Truncated
HOSVD (`Matrix.seqTruncatedHOSVD`) with De Lathauwer–De Moor–Vandewalle /
Vannieuwenhoven–Vandebril–Meerbergen modewise tail bounds, `√d`-quasi-optimality, and Stiefel
compactness existence of global best Tucker approximations.

## Main declarations

* `Matrix.singularValue_eq_zero_of_min_card_le`,
  `Matrix.IsTopLeftSingularBasis.frobenius_norm_one_sub_mul_transpose_mul_sq`,
  `Matrix.IsTopLeftSingularBasis.frobenius_norm_one_sub_mul_transpose_mul_sq_card_right`,
  `Matrix.IsTopLeftSingularBasis.le_frobenius_norm_one_sub_proj_mul_sq`,
  `Matrix.CompactSVD.IsOrderedThinSVD.isTopLeftSingularBasis_submatrix`: zero-tail property of
  singular values beyond `min |m| |n|`, exact Frobenius residual of top-`r` left singular
  projectors, Eckart–Young projector optimality, and thin-SVD extraction.
* `Matrix.CompactSVD.liftOrthonormal`, `Matrix.CompactSVD.IsCompactSVD.liftOrthonormal`,
  `Matrix.CompactSVD.IsOrderedThinSVD.liftOrthonormal`,
  `Matrix.singularValue_orthonormal_mul_mul_transpose`,
  `Matrix.IsTopLeftSingularBasis.orthonormal_mul`: orthonormal sandwich SVD lifting.
* `Matrix.modeUnfold_modeEndo`, `Matrix.multilinearRank_multilinearContract_le`,
  `Matrix.multilinearRank_tuckerDecomp_eval_le`,
  `Matrix.exists_orthogonal_tuckerDecomp_multilinearRank`,
  `Matrix.multilinearRank_le_iff_exists_orthogonal_tuckerDecomp`: mode-endomorphism unfolding law,
  multilinear rank contraction bounds, and exact orthogonal Tucker characterization.
* `Matrix.hosvdFactor`, `Matrix.hosvd`, `Matrix.hosvdModeTailSq`,
  `Matrix.sq_frobeniusNorm_sub_hosvd_eval_le_sum`,
  `Matrix.frobeniusNorm_sub_hosvd_eval_le_sqrt_sum`,
  `Matrix.sq_frobeniusNorm_sub_hosvd_eval_le_mul_of_rank_le`,
  `Matrix.frobeniusNorm_sub_hosvd_eval_le_sqrt_mul_of_rank_le`,
  `Matrix.TuckerDecomp.rank_modeUnfold_eval_le`,
  `Matrix.frobeniusNorm_sub_hosvd_eval_le_sqrt_mul_of_tucker`,
  `Matrix.exists_best_tuckerDecomp`: truncated HOSVD, modewise tail bounds, `√d`-quasi-optimality,
  and existence of a global best Tucker approximation.
* `Matrix.seqHosvdFactor`, `Matrix.seqTruncatedHOSVD`,
  `Matrix.seqTruncatedHOSVD_factors`, `Matrix.isOrthogonal_seqTruncatedHOSVD`,
  `Matrix.sq_frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_sum`,
  `Matrix.frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_sqrt_sum`,
  `Matrix.sq_frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_mul_of_rank_le`,
  `Matrix.frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_sqrt_mul_of_rank_le`,
  `Matrix.frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_sqrt_mul_of_tucker`: Sequentially Truncated
  HOSVD (ST-HOSVD) with modewise tail bounds and `√d`-quasi-optimality.
* `Matrix.exists_three_mode_hosvd_last_mode_pos`,
  `Matrix.frobeniusNorm_sub_seqTruncatedHOSVD_idTensorFinTwo`: concrete `d = 3` and `2 × 2`
  truncation witnesses.

## References

* L. De Lathauwer, B. De Moor, and J. Vandewalle, "A multilinear singular value decomposition",
  *SIAM J. Matrix Anal. Appl.* 21 (2000), no. 4, 1253–1278.
* T. G. Kolda and B. W. Bader, "Tensor decompositions and applications", *SIAM Rev.* 51 (2009),
  no. 3, 455–500.
* N. Vannieuwenhoven, R. Vandebril, and K. Meerbergen, "A new truncation strategy for the
  higher-order singular value decomposition", *SIAM J. Sci. Comput.* 34 (2012), no. 2,
  A1027–A1052.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2012.
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer, 2012.
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### Private Euclidean and Frobenius Helpers -/

section PrivateHelpers

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma one_toEuclideanLin_eq {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma inner_toEuclideanLin_right {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma norm_transpose_toEuclideanLin_le {m r : Type*} [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols)
    (y : EuclideanSpace ℝ m) : ‖Uᵀ.toEuclideanLin y‖ ≤ ‖y‖ := by
  calc ‖Uᵀ.toEuclideanLin y‖ ≤ spectralNorm Uᵀ * ‖y‖ := norm_toEuclideanLin_le_spectralNorm Uᵀ y
    _ ≤ 1 * ‖y‖ := by
        rw [spectralNorm_transpose]
        exact mul_le_mul_of_nonneg_right hU.spectralNorm_le_one (norm_nonneg y)
    _ = ‖y‖ := one_mul _

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frobenius_norm_sq_eq_sum_sq, Matrix.trace]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma isSymmetric_toEuclideanLin_of_transpose_eq {k : Type*} [Fintype k] [DecidableEq k]
    {S : Matrix k k ℝ} (hS : Sᵀ = S) : S.toEuclideanLin.IsSymmetric := fun x y ↦ by
  rw [inner_toEuclideanLin_right, hS]

private lemma trace_eq_sum_eigenvalues {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} (hS : Sᵀ = S) :
    let hSymm := isSymmetric_toEuclideanLin_of_transpose_eq hS
    let hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := by simp [finrank_euclideanSpace]
    S.trace = ∑ t : Fin r, hSymm.eigenvalues hr t := by
  intro hSymm hr
  let b := hSymm.eigenvectorBasis hr; let e := EuclideanSpace.basisFun (Fin r) ℝ
  have h1 : S.trace = ∑ i : Fin r, ⟪e i, S.toEuclideanLin (e i)⟫_ℝ := by
    rw [Matrix.trace]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [e, EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.inner_single_left]
  have hparseval : ∀ i : Fin r, ⟪e i, S.toEuclideanLin (e i)⟫_ℝ =
      ∑ t : Fin r, hSymm.eigenvalues hr t * ⟪b t, e i⟫_ℝ ^ 2 := fun i ↦ by
    conv_lhs => rhs; rw [(b.sum_repr' (e i)).symm]
    rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, hSymm.apply_eigenvectorBasis hr t, inner_smul_right, inner_smul_right,
      real_inner_comm (e i) (b t)]
    simp only [RCLike.ofReal_real_eq_id, id_eq]; ring
  rw [h1]; simp_rw [hparseval]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hnorm : ∑ i : Fin r, ⟪b t, e i⟫_ℝ ^ 2 = 1 := by
    have hp := e.sum_sq_norm_inner_right (b t)
    have heq : (∑ i : Fin r, ‖⟪e i, b t⟫_ℝ‖ ^ 2) = ∑ i : Fin r, ⟪b t, e i⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    rw [← heq, hp, b.norm_eq_one t, one_pow]
  rw [← Finset.mul_sum, hnorm, mul_one]

private lemma gram_eigenvalue_eq_norm_sq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) {k : ℕ} (Q : Matrix m (Fin k) ℝ) (t : Fin k)
    (hSymm : (Qᵀ * (A * Aᵀ) * Q).toEuclideanLin.IsSymmetric)
    (hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k) :
    hSymm.eigenvalues hk t =
      ‖Aᵀ.toEuclideanLin (Q.toEuclideanLin (hSymm.eigenvectorBasis hk t))‖ ^ 2 := by
  classical
  let b := hSymm.eigenvectorBasis hk
  have h1 : ⟪b t, (Qᵀ * (A * Aᵀ) * Q).toEuclideanLin (b t)⟫_ℝ = hSymm.eigenvalues hk t := by
    rw [hSymm.apply_eigenvectorBasis hk t, inner_smul_right, real_inner_self_eq_norm_sq,
      b.norm_eq_one, one_pow, RCLike.ofReal_real_eq_id, id_eq, mul_one]
  rw [← h1, show (Qᵀ * (A * Aᵀ) * Q).toEuclideanLin (b t) =
      Qᵀ.toEuclideanLin (A.toEuclideanLin (Aᵀ.toEuclideanLin (Q.toEuclideanLin (b t)))) by
    simp only [mul_toEuclideanLin_apply],
    real_inner_comm, inner_toEuclideanLin_right, inner_toEuclideanLin_right,
    Matrix.transpose_transpose, real_inner_self_eq_norm_sq]

end PrivateHelpers

/-! ### 1. Top-`r` Left Singular Basis Residual and Projector Optimality -/

section TopLeftSingularResidual

/-- For any finite real matrix `A : Matrix m n ℝ`, all singular values at indices
`j ≥ min (Fintype.card m) (Fintype.card n)` vanish. -/
theorem singularValue_eq_zero_of_min_card_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {j : ℕ}
    (hj : min (Fintype.card m) (Fintype.card n) ≤ j) : A.singularValue j = 0 :=
  singularValue_eq_zero_of_rank_le ((le_min A.rank_le_card_height A.rank_le_card_width).trans hj)

private lemma sum_Ico_singularValue_sq_eq_of_min_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (r M : ℕ)
    (hM : min (Fintype.card m) (Fintype.card n) ≤ M) :
    ∑ j ∈ Finset.Ico r M, A.singularValue j ^ 2 =
      ∑ j ∈ Finset.Ico r (min (Fintype.card m) (Fintype.card n)), A.singularValue j ^ 2 := by
  symm; refine Finset.sum_subset (Finset.Ico_subset_Ico_right hM) fun j hj hnot ↦ ?_
  have hmin : min (Fintype.card m) (Fintype.card n) ≤ j :=
    not_lt.mp fun hlt ↦ hnot (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hlt⟩)
  rw [A.singularValue_eq_zero_of_min_card_le hmin, zero_pow two_ne_zero]

private lemma block_gram_blocks {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℝ} {r s : ℕ} {Z : Matrix m (Fin r) ℝ} {Z_perp : Matrix m (Fin s) ℝ}
    (hZ_orth : Z.IsOrthonormalCols)
    (hZ_inv : ∀ x ∈ LinearMap.range Z.toEuclideanLin,
      (A * Aᵀ).toEuclideanLin x ∈ LinearMap.range Z.toEuclideanLin)
    (hZZp : Zᵀ * Z_perp = 0) (hsum : Z * Zᵀ + Z_perp * Z_perpᵀ = 1) :
    (A * Aᵀ) * Z = Z * (Zᵀ * (A * Aᵀ) * Z) ∧
    (A * Aᵀ) * Z_perp = Z_perp * (Z_perpᵀ * (A * Aᵀ) * Z_perp) := by
  have hZpZ : Z_perpᵀ * Z = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg transpose hZZp
  have hZZ_AA : Z * Zᵀ * (A * Aᵀ * Z) = A * Aᵀ * Z := by
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
    have hmem : (A * Aᵀ * Z).toEuclideanLin x ∈ LinearMap.range Z.toEuclideanLin := by
      simpa only [mul_toEuclideanLin_apply] using hZ_inv (Z.toEuclideanLin x) ⟨x, rfl⟩
    rw [mul_toEuclideanLin_apply]
    change (LinearMap.toContinuousLinearMap (Z * Zᵀ).toEuclideanLin) _ = _
    rw [hZ_orth.toEuclideanLin_mul_transpose_eq_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  have hcross₁ : Z_perpᵀ * (A * Aᵀ) * Z = 0 := by
    calc Z_perpᵀ * (A * Aᵀ) * Z = Z_perpᵀ * (Z * Zᵀ * (A * Aᵀ * Z)) := by
          rw [hZZ_AA, Matrix.mul_assoc]
      _ = (Z_perpᵀ * Z) * (Zᵀ * (A * Aᵀ * Z)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hZpZ, Matrix.zero_mul]
  have hcross₂ : Zᵀ * (A * Aᵀ) * Z_perp = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero,
      Matrix.mul_assoc] using congrArg transpose hcross₁
  refine ⟨?_, ?_⟩
  · calc (A * Aᵀ) * Z = (Z * Zᵀ + Z_perp * Z_perpᵀ) * ((A * Aᵀ) * Z) := by rw [hsum, Matrix.one_mul]
      _ = Z * (Zᵀ * (A * Aᵀ) * Z) + Z_perp * (Z_perpᵀ * (A * Aᵀ) * Z) := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Z * (Zᵀ * (A * Aᵀ) * Z) := by rw [hcross₁, Matrix.mul_zero, add_zero]
  · calc (A * Aᵀ) * Z_perp = (Z * Zᵀ + Z_perp * Z_perpᵀ) * ((A * Aᵀ) * Z_perp) := by
          rw [hsum, Matrix.one_mul]
      _ = Z * (Zᵀ * (A * Aᵀ) * Z_perp) + Z_perp * (Z_perpᵀ * (A * Aᵀ) * Z_perp) := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Z_perp * (Z_perpᵀ * (A * Aᵀ) * Z_perp) := by rw [hcross₂, Matrix.mul_zero, zero_add]

private lemma compl_gram_trace_eq_sum_Ico_singularValue_sq
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (hm_pos : 0 < Fintype.card m) {A : Matrix m n ℝ} {r s : ℕ}
    (hs_val : s = Fintype.card m - r) {Z : Matrix m (Fin r) ℝ}
    (hZ : A.IsTopLeftSingularBasis r Z) {Z_perp : Matrix m (Fin s) ℝ}
    (hZp_orth : Z_perp.IsOrthonormalCols) (hZZp : Zᵀ * Z_perp = 0)
    (hsum : Z * Zᵀ + Z_perp * Z_perpᵀ = 1) :
    (Z_perpᵀ * (A * Aᵀ) * Z_perp).trace =
      ∑ j ∈ Finset.Ico r (Fintype.card m), A.singularValue j ^ 2 := by
  rcases (isTopLeftSingularBasis_def A r Z).mp hZ with ⟨hZ_orth, hZ_inv, hZ_low, hZ_up⟩
  let _ : Nonempty (Fin (Fintype.card m)) := ⟨⟨0, hm_pos⟩⟩
  have hr_le : r ≤ Fintype.card m := by simpa only [Fintype.card_fin] using hZ_orth.card_le
  have hrs_add : r + s = Fintype.card m := hs_val ▸ Nat.add_sub_of_le hr_le
  obtain ⟨hmat₁, hmat₂⟩ := block_gram_blocks hZ_orth hZ_inv hZZp hsum
  have hS₁_symm : (Zᵀ * (A * Aᵀ) * Z)ᵀ = Zᵀ * (A * Aᵀ) * Z := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hS₂_symm : (Z_perpᵀ * (A * Aᵀ) * Z_perp)ᵀ = Z_perpᵀ * (A * Aᵀ) * Z_perp := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  let hT₁ := isSymmetric_toEuclideanLin_of_transpose_eq hS₁_symm
  let hT₂ := isSymmetric_toEuclideanLin_of_transpose_eq hS₂_symm
  have hr_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := by simp [finrank_euclideanSpace]
  have hs_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin s)) = s := by simp [finrank_euclideanSpace]
  let b₁ := hT₁.eigenvectorBasis hr_dim; let b₂ := hT₂.eigenvectorBasis hs_dim
  let lam₁ := hT₁.eigenvalues hr_dim; let lam₂ := hT₂.eigenvalues hs_dim
  let v : Fin (Fintype.card m) → EuclideanSpace ℝ m := fun i ↦
    if hi : (i : ℕ) < r then Z.toEuclideanLin (b₁ ⟨i.val, hi⟩)
    else Z_perp.toEuclideanLin (b₂ ⟨i.val - r, by have := i.isLt; omega⟩)
  let μ : Fin (Fintype.card m) → ℝ := fun i ↦
    if hi : (i : ℕ) < r then lam₁ ⟨i.val, hi⟩ else lam₂ ⟨i.val - r, by have := i.isLt; omega⟩
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp only [v, hi, hj, ↓reduceDIte]
    · rw [inner_toEuclideanLin_right, ← mul_toEuclideanLin_apply,
        isOrthonormalCols_iff.mp hZ_orth, one_toEuclideanLin_eq,
        orthonormal_iff_ite.mp b₁.orthonormal]; simp [Fin.ext_iff]
    · rw [inner_toEuclideanLin_right, ← mul_toEuclideanLin_apply, hZZp, map_zero,
        LinearMap.zero_apply, inner_zero_right,
        ite_eq_right_iff.mpr fun (h : i = j) ↦ absurd (h ▸ hi) hj]
    · rw [real_inner_comm, inner_toEuclideanLin_right, ← mul_toEuclideanLin_apply, hZZp,
        map_zero, LinearMap.zero_apply, inner_zero_right,
        ite_eq_right_iff.mpr fun (h : i = j) ↦ absurd (h ▸ hj) hi]
    · rw [inner_toEuclideanLin_right, ← mul_toEuclideanLin_apply,
        isOrthonormalCols_iff.mp hZp_orth, one_toEuclideanLin_eq,
        orthonormal_iff_ite.mp b₂.orthonormal]
      have hiff : (⟨i.val - r, by have := i.isLt; omega⟩ : Fin s) =
          ⟨j.val - r, by have := j.isLt; omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      simp [hiff]
  have hm_dim : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card (Fin (Fintype.card m)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let b0 := basisOfOrthonormalOfCardEqFinrank hv_ortho hm_dim.symm
  let b : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m) :=
    b0.toOrthonormalBasis (by rw [show (⇑b0) = v from funext fun i ↦ by simp [b0]]; exact hv_ortho)
  have hgram_eq : LinearMap.adjoint Aᵀ.toEuclideanLin ∘ₗ Aᵀ.toEuclideanLin =
      (A * Aᵀ).toEuclideanLin := by
    have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [show LinearMap.adjoint Aᵀ.toEuclideanLin = A.toEuclideanLin by
      rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_adjoint]]
    exact LinearMap.ext fun x ↦ (mul_toEuclideanLin_apply A Aᵀ x).symm
  have heig : ∀ i : Fin (Fintype.card m),
      (LinearMap.adjoint Aᵀ.toEuclideanLin ∘ₗ Aᵀ.toEuclideanLin) (b i) = (μ i : ℝ) • b i := by
    intro i; rw [hgram_eq, show b i = v i by simp [b, b0]]; dsimp only [v, μ]
    split_ifs with hi
    · rw [← mul_toEuclideanLin_apply, hmat₁, mul_toEuclideanLin_apply,
        hT₁.apply_eigenvectorBasis hr_dim ⟨i.val, hi⟩, RCLike.ofReal_real_eq_id, id_eq, map_smul]
    · rw [← mul_toEuclideanLin_apply, hmat₂, mul_toEuclideanLin_apply,
        hT₂.apply_eigenvectorBasis hs_dim ⟨i.val - r, by have := i.isLt; omega⟩,
        RCLike.ofReal_real_eq_id, id_eq, map_smul]
  have hlam₁_ge : ∀ t : Fin r, A.singularValue (r - 1) ^ 2 ≤ lam₁ t := fun t ↦ by
    have hr0 : r ≠ 0 := Nat.ne_zero_of_lt t.isLt
    let u := Z.toEuclideanLin (b₁ t)
    have hu_norm : ‖u‖ = 1 := by rw [hZ_orth.norm_toEuclideanLin, b₁.norm_eq_one]
    have hlow := hZ_low u ⟨b₁ t, rfl⟩
    simp only [hr0, ↓reduceIte, hu_norm, mul_one] at hlow
    rw [show lam₁ t = _ from gram_eigenvalue_eq_norm_sq A Z t hT₁ hr_dim]
    exact pow_le_pow_left₀ (A.singularValue_nonneg _) hlow 2
  have hlam₂_le : ∀ t : Fin s, lam₂ t ≤ A.singularValue r ^ 2 := fun t ↦ by
    let w := Z_perp.toEuclideanLin (b₂ t)
    have hw_orth : w ∈ (LinearMap.range Z.toEuclideanLin)ᗮ := fun _ ⟨c, hc⟩ ↦ by
      rw [← hc, inner_toEuclideanLin_right, ← mul_toEuclideanLin_apply, hZZp, map_zero,
        LinearMap.zero_apply, inner_zero_right]
    have hup := hZ_up w hw_orth
    rw [show ‖w‖ = 1 by rw [hZp_orth.norm_toEuclideanLin, b₂.norm_eq_one], mul_one] at hup
    rw [show lam₂ t = _ from gram_eigenvalue_eq_norm_sq A Z_perp t hT₂ hs_dim]
    exact pow_le_pow_left₀ (norm_nonneg _) hup 2
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    by_cases hj : (j : ℕ) < r <;> by_cases hi : (i : ℕ) < r <;> simp only [μ, hi, hj, ↓reduceDIte]
    · exact hT₁.eigenvalues_antitone hr_dim (show (⟨i.val, hi⟩ : Fin r) ≤ ⟨j.val, hj⟩ from hij)
    · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) hj) hi
    · exact (hlam₂_le _).trans ((pow_le_pow_left₀ (A.singularValue_nonneg r)
        (A.singularValue_antitone (by omega)) 2).trans (hlam₁_ge _))
    · exact hT₂.eigenvalues_antitone hs_dim
        (show (⟨i.val - r, by have := i.isLt; omega⟩ : Fin s) ≤
            ⟨j.val - r, by have := j.isLt; omega⟩ by
          simp only [Fin.le_iff_val_le_val]; omega)
  have hμ_eq : ∀ i : Fin (Fintype.card m), A.singularValue i ^ 2 = μ i := fun i ↦ by
    rw [← A.singularValue_transpose i, singularValue_def]
    exact Aᵀ.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hμ_anti heig i
  rw [trace_eq_sum_eigenvalues hS₂_symm]
  refine Finset.sum_bij (fun (t : Fin s) _ ↦ r + t.val)
    (fun t _ ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right r t.val, by have := t.isLt; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ⟨⟨j - r, by
        have := (Finset.mem_Ico.mp hj).1; have := (Finset.mem_Ico.mp hj).2; omega⟩,
      Finset.mem_univ _, Nat.add_sub_of_le (Finset.mem_Ico.mp hj).1⟩)
    fun t _ ↦ ?_
  have hspec := hμ_eq ⟨r + t.val, by have := t.isLt; omega⟩
  have hnotlt : ¬ (r + t.val < r) := by omega
  simp only [μ, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] at hspec
  exact hspec.symm

open scoped Matrix.Norms.Frobenius in
/-- **Exact Frobenius residual of a top-`r` left singular projector**: for any real matrix
`A : Matrix m n ℝ` and any top-`r` left singular basis `Z : Matrix m (Fin r) ℝ` of `A`,
`‖(1 - Z * Zᵀ) * A‖ ^ 2 = ∑ j ∈ Finset.Ico r (min (Fintype.card m) (Fintype.card n)), σ_j(A) ^ 2`.
-/
theorem IsTopLeftSingularBasis.frobenius_norm_one_sub_mul_transpose_mul_sq
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {r : ℕ} {Z : Matrix m (Fin r) ℝ} (hZ : A.IsTopLeftSingularBasis r Z) :
    ‖(1 - Z * Zᵀ) * A‖ ^ 2 =
      ∑ j ∈ Finset.Ico r (min (Fintype.card m) (Fintype.card n)), A.singularValue j ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hm0 | hm_pos
  · have : IsEmpty m := Fintype.card_eq_zero_iff.mp hm0
    simp [frobenius_norm_sq_eq_sum_sq]
  · obtain ⟨Z_perp, hZp_orth, hZZp, hsum⟩ :=
      exists_isOrthonormalCols_compl_of_fintype ((isTopLeftSingularBasis_def A r Z).mp hZ).1
    have hres_eq : ‖(1 - Z * Zᵀ) * A‖ ^ 2 = (Z_perpᵀ * (A * Aᵀ) * Z_perp).trace := by
      rw [(eq_sub_of_add_eq' hsum).symm, Matrix.mul_assoc, hZp_orth.frobenius_norm_mul_left_eq,
        frobenius_norm_sq_eq_trace_mul_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hres_eq,
      compl_gram_trace_eq_sum_Ico_singularValue_sq hm_pos (by simp) hZ hZp_orth hZZp hsum,
      sum_Ico_singularValue_sq_eq_of_min_le A r (Fintype.card m) (min_le_left _ _)]

open scoped Matrix.Norms.Frobenius in
/-- Column-dimension tail form of
`Matrix.IsTopLeftSingularBasis.frobenius_norm_one_sub_mul_transpose_mul_sq`:
`‖(1 - Z * Zᵀ) * A‖ ^ 2 = ∑ j ∈ Finset.Ico r (Fintype.card n), A.singularValue j ^ 2`. -/
theorem IsTopLeftSingularBasis.frobenius_norm_one_sub_mul_transpose_mul_sq_card_right
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {r : ℕ} {Z : Matrix m (Fin r) ℝ} (hZ : A.IsTopLeftSingularBasis r Z) :
    ‖(1 - Z * Zᵀ) * A‖ ^ 2 = ∑ j ∈ Finset.Ico r (Fintype.card n), A.singularValue j ^ 2 := by
  rw [hZ.frobenius_norm_one_sub_mul_transpose_mul_sq,
    sum_Ico_singularValue_sq_eq_of_min_le A r (Fintype.card n) (min_le_right _ _)]

open scoped Matrix.Norms.Frobenius in
private lemma sum_Ico_singularValue_sq_le_frobenius_norm_sub_sq_of_rank_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {B : Matrix m n ℝ} {r : ℕ} (hB : B.rank ≤ r) :
    ∑ j ∈ Finset.Ico r (min (Fintype.card m) (Fintype.card n)), A.singularValue j ^ 2 ≤
      ‖A - B‖ ^ 2 := by
  refine le_trans (le_of_eq ?_) (sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A hB)
  exact Finset.sum_bij
    (fun j hj ↦ ⟨j, lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (Nat.min_comm _ _).le⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j hj ↦ ⟨j.val, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2,
      lt_of_lt_of_le j.isLt (Nat.min_comm _ _).le⟩, Fin.ext rfl⟩)
    fun _ _ ↦ by rw [singularValue_def]

open scoped Matrix.Norms.Frobenius in
/-- **Eckart–Young projector optimality**: a top-`r` left singular basis `Z` of `A` minimizes the
Frobenius projection residual `‖(1 - Q * Qᵀ) * A‖ ^ 2` among all orthonormal-column matrices
`Q : Matrix m (Fin r) ℝ`. -/
theorem IsTopLeftSingularBasis.le_frobenius_norm_one_sub_proj_mul_sq
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {r : ℕ} {Z Q : Matrix m (Fin r) ℝ}
    (hZ : A.IsTopLeftSingularBasis r Z) (hQ : Q.IsOrthonormalCols) :
    ‖(1 - Z * Zᵀ) * A‖ ^ 2 ≤ ‖(1 - Q * Qᵀ) * A‖ ^ 2 := by
  rw [hZ.frobenius_norm_one_sub_mul_transpose_mul_sq, Matrix.sub_mul, Matrix.one_mul]
  exact sum_Ico_singularValue_sq_le_frobenius_norm_sub_sq_of_rank_le A <| by
    rw [Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left Q (Qᵀ * A)).trans_eq (hQ.rank_eq_card.trans (Fintype.card_fin r))

/-- For any ordered thin SVD `D : CompactSVD M N (min M N)` of `A : Matrix (Fin M) (Fin N) ℝ` and
any `n ≤ min M N`, the leading `n` columns `D.U.submatrix id (Fin.castLE hn)` form a top-`n` left
singular basis of `A`. -/
theorem CompactSVD.IsOrderedThinSVD.isTopLeftSingularBasis_submatrix
    {M N n : ℕ} {D : CompactSVD M N (min M N)} {A : Matrix (Fin M) (Fin N) ℝ}
    (hD : D.IsOrderedThinSVD A) (hn : n ≤ min M N) :
    A.IsTopLeftSingularBasis n (D.U.submatrix id (Fin.castLE hn)) := by
  rcases (CompactSVD.isOrderedThinSVD_def D A).mp hD with ⟨hC, _⟩
  rcases (CompactSVD.isCompactSVD_def D A).mp hC with ⟨hU, hV, _, hA_eq⟩
  set Z : Matrix (Fin M) (Fin n) ℝ := D.U.submatrix id (Fin.castLE hn)
  set Vn : Matrix (Fin N) (Fin n) ℝ := D.V.submatrix id (Fin.castLE hn)
  set E : Matrix (Fin (min M N)) (Fin n) ℝ :=
    (1 : Matrix (Fin (min M N)) (Fin (min M N)) ℝ).submatrix id (Fin.castLE hn)
  have hZE : D.U * E = Z := by ext i j; simp [E, Z, Matrix.mul_apply, Matrix.one_apply]
  have hVnE : D.V * E = Vn := by ext i j; simp [E, Vn, Matrix.mul_apply, Matrix.one_apply]
  have hE_orth : E.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j
    simp [E, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj]
  have hZ_orth : Z.IsOrthonormalCols := hZE ▸ hU.mul hE_orth
  have hVn_orth : Vn.IsOrthonormalCols := hVnE ▸ hV.mul hE_orth
  have hdiagE : ∀ f : Fin (min M N) → ℝ,
      Matrix.diagonal f * E = E * Matrix.diagonal (fun j : Fin n ↦ f (Fin.castLE hn j)) := by
    intro f; ext i j
    simp only [E, Matrix.diagonal_mul, Matrix.mul_diagonal, submatrix_apply, id_eq,
      Matrix.one_apply]
    split_ifs with hij <;> [ (rw [hij]; ring); simp ]
  have hAtZ : Aᵀ * Z = Vn * Matrix.diagonal (fun j : Fin n ↦ D.s (Fin.castLE hn j)) := by
    rw [hA_eq, CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, ← hZE]
    calc D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * E)
        = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * E := by simp only [Matrix.mul_assoc]
      _ = Vn * Matrix.diagonal (fun j : Fin n ↦ D.s (Fin.castLE hn j)) := by
          rw [isOrthonormalCols_iff.mp hU, Matrix.mul_one, Matrix.mul_assoc, hdiagE,
            ← Matrix.mul_assoc, hVnE]
  have hAAtZ : (A * Aᵀ) * Z = Z * Matrix.diagonal (fun j : Fin n ↦ D.s (Fin.castLE hn j) ^ 2) := by
    calc (A * Aᵀ) * Z = (D.U * Matrix.diagonal D.s * D.Vᵀ) *
            (Vn * Matrix.diagonal (fun j : Fin n ↦ D.s (Fin.castLE hn j))) := by
          rw [Matrix.mul_assoc, hAtZ, hA_eq, CompactSVD.eval_def]
      _ = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * E *
            Matrix.diagonal (fun j : Fin n ↦ D.s (Fin.castLE hn j)) := by
          rw [← hVnE]; simp only [Matrix.mul_assoc]
      _ = Z * Matrix.diagonal (fun j : Fin n ↦ D.s (Fin.castLE hn j) ^ 2) := by
          rw [isOrthonormalCols_iff.mp hV, Matrix.mul_one, Matrix.mul_assoc D.U, hdiagE,
            ← Matrix.mul_assoc D.U E, hZE, Matrix.mul_assoc, diagonal_mul_diagonal]
          congr 2; funext j; exact (sq _).symm
  have hs_eq : ∀ k : Fin (min M N), D.s k = A.singularValue k := fun k ↦ by
    rw [hD.singularValues_eq k, singularValue_def]
  refine (isTopLeftSingularBasis_def A n Z).mpr ⟨hZ_orth, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩; rw [← mul_toEuclideanLin_apply, hAAtZ, mul_toEuclideanLin_apply]
    exact ⟨_, rfl⟩
  · rintro _ ⟨c, rfl⟩; split_ifs with hn0
    · simp
    · rw [hZ_orth.norm_toEuclideanLin, ← mul_toEuclideanLin_apply, hAtZ,
        mul_toEuclideanLin_apply, hVn_orth.norm_toEuclideanLin]
      refine (sq_le_sq₀ (mul_nonneg (A.singularValue_nonneg _) (norm_nonneg _))
        (norm_nonneg _)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsv_le : A.singularValue (n - 1) ≤ D.s (Fin.castLE hn j) := by
        rw [hs_eq (Fin.castLE hn j), Fin.val_castLE]
        exact A.singularValue_antitone (by have := j.isLt; omega)
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (A.singularValue_nonneg _) hsv_le 2) (sq_nonneg _)
  · intro y hy
    have hy_zero : ∀ k : Fin (min M N), (k : ℕ) < n → (D.Uᵀ.toEuclideanLin y).ofLp k = 0 := by
      intro k hk; let j : Fin n := ⟨k.val, hk⟩
      have h0 : ⟪Z.toEuclideanLin (EuclideanSpace.single j 1), y⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (⟨EuclideanSpace.single j 1, rfl⟩ : _ ∈ LinearMap.range Z.toEuclideanLin) hy
      rw [inner_toEuclideanLin_right] at h0
      have hcoord : (Zᵀ.toEuclideanLin y).ofLp j = (D.Uᵀ.toEuclideanLin y).ofLp k := by
        simp only [Z, j, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]; rfl
      rw [← hcoord]; simpa [EuclideanSpace.inner_single_left] using h0
    have hAt_eq : Aᵀ = D.V * (Matrix.diagonal D.s * D.Uᵀ) := by
      rw [hA_eq, CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose]
    have hnorm_sq : ‖Aᵀ.toEuclideanLin y‖ ^ 2 ≤ A.singularValue n ^ 2 * ‖y‖ ^ 2 := by
      rw [hAt_eq, mul_toEuclideanLin_apply, hV.norm_toEuclideanLin, mul_toEuclideanLin_apply,
        EuclideanSpace.norm_sq_eq]
      set w := D.Uᵀ.toEuclideanLin y
      have hterm : ∑ k : Fin (min M N), ‖((Matrix.diagonal D.s).toEuclideanLin w).ofLp k‖ ^ 2 ≤
          A.singularValue n ^ 2 * ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
          WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
        by_cases hk : (k : ℕ) < n
        · rw [hy_zero k hk, mul_zero, zero_pow two_ne_zero]; positivity
        · rw [mul_pow, hs_eq k]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (A.singularValue_nonneg _)
              (A.singularValue_antitone (not_lt.mp hk)) 2) (sq_nonneg _)
      exact hterm.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg w) (norm_transpose_toEuclideanLin_le hU y) 2) (sq_nonneg _))
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (A.singularValue_nonneg n) (norm_nonneg y))).mp
        (hnorm_sq.trans_eq (mul_pow _ _ _).symm)

end TopLeftSingularResidual

/-! ### 2. Orthonormal Sandwich SVD Lifting -/

section SandwichSVDLifting

section FinLift
variable {M N r₁ r₂ k : ℕ}

/-- Lift a compact SVD `D : CompactSVD r₁ r₂ k` along left and right factor matrices
`U : Matrix (Fin M) (Fin r₁) ℝ` and `V : Matrix (Fin N) (Fin r₂) ℝ` to form
`⟨U * D.U, D.s, V * D.V⟩ : CompactSVD M N k`. -/
@[expose] def CompactSVD.liftOrthonormal (U : Matrix (Fin M) (Fin r₁) ℝ)
    (V : Matrix (Fin N) (Fin r₂) ℝ) (D : CompactSVD r₁ r₂ k) : CompactSVD M N k :=
  ⟨U * D.U, D.s, V * D.V⟩

/-- Definitional expansion of `Matrix.CompactSVD.liftOrthonormal`. -/
theorem CompactSVD.liftOrthonormal_def (U : Matrix (Fin M) (Fin r₁) ℝ)
    (V : Matrix (Fin N) (Fin r₂) ℝ) (D : CompactSVD r₁ r₂ k) :
    D.liftOrthonormal U V = ⟨U * D.U, D.s, V * D.V⟩ := rfl

@[simp, grind =] theorem CompactSVD.liftOrthonormal_U (U : Matrix (Fin M) (Fin r₁) ℝ)
    (V : Matrix (Fin N) (Fin r₂) ℝ) (D : CompactSVD r₁ r₂ k) :
    (D.liftOrthonormal U V).U = U * D.U := rfl

@[simp, grind =] theorem CompactSVD.liftOrthonormal_s (U : Matrix (Fin M) (Fin r₁) ℝ)
    (V : Matrix (Fin N) (Fin r₂) ℝ) (D : CompactSVD r₁ r₂ k) :
    (D.liftOrthonormal U V).s = D.s := rfl

@[simp, grind =] theorem CompactSVD.liftOrthonormal_V (U : Matrix (Fin M) (Fin r₁) ℝ)
    (V : Matrix (Fin N) (Fin r₂) ℝ) (D : CompactSVD r₁ r₂ k) :
    (D.liftOrthonormal U V).V = V * D.V := rfl

/-- Evaluating `D.liftOrthonormal U V` yields the sandwich product `U * D.eval * Vᵀ`. -/
@[simp, grind =] theorem CompactSVD.liftOrthonormal_eval (U : Matrix (Fin M) (Fin r₁) ℝ)
    (V : Matrix (Fin N) (Fin r₂) ℝ) (D : CompactSVD r₁ r₂ k) :
    (D.liftOrthonormal U V).eval = U * D.eval * Vᵀ := by
  rw [CompactSVD.eval_def, CompactSVD.eval_def, CompactSVD.liftOrthonormal_U,
    CompactSVD.liftOrthonormal_s, CompactSVD.liftOrthonormal_V, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **Orthonormal sandwich compact SVD lifting**: if `U` and `V` have orthonormal columns and `D`
is a compact SVD of `C`, then `D.liftOrthonormal U V` is a compact SVD of `U * C * Vᵀ`. -/
theorem CompactSVD.IsCompactSVD.liftOrthonormal
    {U : Matrix (Fin M) (Fin r₁) ℝ} {V : Matrix (Fin N) (Fin r₂) ℝ}
    {D : CompactSVD r₁ r₂ k} {C : Matrix (Fin r₁) (Fin r₂) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hD : D.IsCompactSVD C) :
    (D.liftOrthonormal U V).IsCompactSVD (U * C * Vᵀ) := by
  rcases (CompactSVD.isCompactSVD_def D C).mp hD with ⟨hDU, hDV, hs, hC⟩
  exact (CompactSVD.isCompactSVD_def _ _).mpr
    ⟨hU.mul hDU, hV.mul hDV, hs, by rw [CompactSVD.liftOrthonormal_eval, ← hC]⟩

/-- **Orthonormal sandwich ordered thin SVD lifting**: when `min r₁ r₂ = min M N`, lifting an
ordered thin SVD `D` of `C` along orthonormal-column matrices `U` and `V` yields an ordered thin
SVD of `U * C * Vᵀ`. -/
theorem CompactSVD.IsOrderedThinSVD.liftOrthonormal
    {U : Matrix (Fin M) (Fin r₁) ℝ} {V : Matrix (Fin N) (Fin r₂) ℝ}
    {D : CompactSVD r₁ r₂ (min r₁ r₂)} {C : Matrix (Fin r₁) (Fin r₂) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hD : D.IsOrderedThinSVD C) (hmin : min r₁ r₂ = min M N) :
    ((D.liftOrthonormal U V).castRank hmin).IsOrderedThinSVD (U * C * Vᵀ) := by
  rcases (CompactSVD.isOrderedThinSVD_def D C).mp hD with ⟨hC, hanti⟩
  refine (CompactSVD.isOrderedThinSVD_def _ _).mpr
    ⟨(hC.liftOrthonormal hU hV).castRank hmin, fun i j hij ↦ ?_⟩
  simpa only [CompactSVD.castRank_s, CompactSVD.liftOrthonormal_s, Function.comp_apply] using
    hanti (show Fin.cast hmin.symm i ≤ Fin.cast hmin.symm j from hij)

end FinLift

/-- Two-sided orthonormal sandwich invariance of singular values: if `U` and `V` have orthonormal
columns, then `(U * C * Vᵀ).singularValue j = C.singularValue j` for all `j : ℕ`. -/
theorem singularValue_orthonormal_mul_mul_transpose
    {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {U : Matrix m₁ m₂ ℝ} {V : Matrix n₁ n₂ ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (C : Matrix m₂ n₂ ℝ) (j : ℕ) :
    (U * C * Vᵀ).singularValue j = C.singularValue j := by
  rw [Matrix.mul_assoc, hU.singularValue_mul_left, hV.singularValue_mul_transpose_right]

/-- **Orthonormal sandwich lifting of top-`n` left singular bases**: if `U` and `V` have
orthonormal columns and `Uc` is a top-`n` left singular basis of `C`, then `U * Uc` is a top-`n`
left singular basis of `U * C * Vᵀ`. -/
theorem IsTopLeftSingularBasis.orthonormal_mul
    {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {U : Matrix m₁ m₂ ℝ} {V : Matrix n₁ n₂ ℝ} {C : Matrix m₂ n₂ ℝ}
    {n : ℕ} {Uc : Matrix m₂ (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hC : C.IsTopLeftSingularBasis n Uc) :
    (U * C * Vᵀ).IsTopLeftSingularBasis n (U * Uc) := by
  rcases (isTopLeftSingularBasis_def C n Uc).mp hC with ⟨hUc_orth, hUc_inv, hUc_low, hUc_up⟩
  set B : Matrix m₁ n₁ ℝ := U * C * Vᵀ
  have hB_sv : ∀ j, B.singularValue j = C.singularValue j :=
    singularValue_orthonormal_mul_mul_transpose hU hV C
  have hBBt : B * Bᵀ = U * (C * Cᵀ) * Uᵀ := by
    calc (U * C * Vᵀ) * (U * C * Vᵀ)ᵀ = U * C * (Vᵀ * V) * Cᵀ * Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = U * (C * Cᵀ) * Uᵀ := by
          rw [isOrthonormalCols_iff.mp hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hBt : Bᵀ = V * (Cᵀ * Uᵀ) := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine (isTopLeftSingularBasis_def B n (U * Uc)).mpr ⟨hU.mul hUc_orth, ?_, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩; rw [hBBt, mul_toEuclideanLin_apply U Uc w]
    have hUz : Uᵀ.toEuclideanLin (U.toEuclideanLin (Uc.toEuclideanLin w)) = Uc.toEuclideanLin w :=
      by rw [← mul_toEuclideanLin_apply, isOrthonormalCols_iff.mp hU, one_toEuclideanLin_eq]
    rw [mul_toEuclideanLin_apply, mul_toEuclideanLin_apply, hUz]
    obtain ⟨w', hw'⟩ := hUc_inv (Uc.toEuclideanLin w) ⟨w, rfl⟩
    exact ⟨w', by rw [mul_toEuclideanLin_apply, hw']⟩
  · rintro _ ⟨w, rfl⟩; rw [mul_toEuclideanLin_apply U Uc w]
    have hUz : Uᵀ.toEuclideanLin (U.toEuclideanLin (Uc.toEuclideanLin w)) = Uc.toEuclideanLin w :=
      by rw [← mul_toEuclideanLin_apply, isOrthonormalCols_iff.mp hU, one_toEuclideanLin_eq]
    rw [hU.norm_toEuclideanLin, hBt, mul_toEuclideanLin_apply, hV.norm_toEuclideanLin,
      mul_toEuclideanLin_apply, hUz]
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte, hB_sv]; simpa only [hn0, ↓reduceIte] using hUc_low _ ⟨w, rfl⟩
  · intro y hy
    have hz_orth : Uᵀ.toEuclideanLin y ∈ (LinearMap.range Uc.toEuclideanLin)ᗮ := fun _ ⟨w, hw⟩ ↦ by
      rw [← hw, ← inner_toEuclideanLin_right, ← mul_toEuclideanLin_apply]
      exact Submodule.inner_right_of_mem_orthogonal
        (⟨w, rfl⟩ : _ ∈ LinearMap.range (U * Uc).toEuclideanLin) hy
    rw [hBt, mul_toEuclideanLin_apply, hV.norm_toEuclideanLin, mul_toEuclideanLin_apply, hB_sv n]
    exact (hUc_up _ hz_orth).trans
      (mul_le_mul_of_nonneg_left (norm_transpose_toEuclideanLin_le hU y) (C.singularValue_nonneg n))

end SandwichSVDLifting

/-! ### 3. Mode-`k` endomorphism unfolding and exact orthogonal Tucker characterization -/

section ModeUnfoldAndMultilinearRank

/-- Mode-`k` unfolding converts single-mode action `modeEndo k P` into left multiplication
by `P`. -/
theorem modeUnfold_modeEndo {R : Type*} [CommSemiring R] {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (P : Matrix (Fin (n k)) (Fin (n k)) R) (X : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k (modeEndo k P X) = P * modeUnfold k X := by
  rw [modeEndo_def, modeUnfold_multilinearContract, singleModeEndo_same,
    show (fun j : {j : Fin d // j ≠ k} ↦
      singleModeEndo (Θ := fun d' ↦ Fin (n d')) k P j.val) = fun _ ↦ 1 from
        funext fun j ↦ singleModeEndo_ne (Θ := fun d' ↦ Fin (n d')) k P j.property,
    modeKronOp_one, transpose_one, Matrix.mul_one]

/-- Mode-`k` multilinear rank of `multilinearContract U G` is bounded by `(U k).rank`. -/
theorem multilinearRank_multilinearContract_le_left {d : ℕ} {m r : Fin d → ℕ} {K : Type*}
    [CommSemiring K] [StrongRankCondition K]
    (U : (j : Fin d) → Matrix (Fin (m j)) (Fin (r j)) K)
    (G : ((j : Fin d) → Fin (r j)) → K) (k : Fin d) :
    multilinearRank (multilinearContract U G) k ≤ (U k).rank := by
  rw [multilinearRank_apply, modeUnfold_multilinearContract]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)

/-- Mode-`k` multilinear rank of `multilinearContract U G` is bounded by `multilinearRank G k`. -/
theorem multilinearRank_multilinearContract_le_right {d : ℕ} {m r : Fin d → ℕ} {K : Type*}
    [CommSemiring K] [StrongRankCondition K]
    (U : (j : Fin d) → Matrix (Fin (m j)) (Fin (r j)) K)
    (G : ((j : Fin d) → Fin (r j)) → K) (k : Fin d) :
    multilinearRank (multilinearContract U G) k ≤ multilinearRank G k := by
  rw [multilinearRank_apply, multilinearRank_apply, modeUnfold_multilinearContract]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- All-mode multilinear contraction bounds mode-`k` multilinear rank by both the `k`-th factor
rank `(U k).rank` and the core multilinear rank `multilinearRank G k`. -/
theorem multilinearRank_multilinearContract_le {d : ℕ} {m r : Fin d → ℕ} {K : Type*}
    [CommSemiring K] [StrongRankCondition K]
    (U : (j : Fin d) → Matrix (Fin (m j)) (Fin (r j)) K)
    (G : ((j : Fin d) → Fin (r j)) → K) :
    (∀ k, multilinearRank (multilinearContract U G) k ≤ (U k).rank) ∧
      (∀ k, multilinearRank (multilinearContract U G) k ≤ multilinearRank G k) :=
  ⟨multilinearRank_multilinearContract_le_left U G,
    multilinearRank_multilinearContract_le_right U G⟩

/-- The evaluation of a Tucker decomposition of core shape `r` has mode-`k` multilinear rank at
most `r k` in every mode `k`. -/
theorem multilinearRank_tuckerDecomp_eval_le {d : ℕ} {n r : Fin d → ℕ} {K : Type*}
    [CommSemiring K] [StrongRankCondition K] (T : TuckerDecomp d n r K) (k : Fin d) :
    multilinearRank T.eval k ≤ r k := by
  rw [TuckerDecomp.eval_def]
  exact (multilinearRank_multilinearContract_le_left T.factors T.core k).trans
    (T.factors k).rank_le_width

/-- Extending the prefix projector length from `s` to `s + 1` applies `U ⟨s, hs⟩ * (U ⟨s, hs⟩)ᵀ`
on mode `⟨s, hs⟩`. -/
theorem multilinearContract_prefixProjMatrix_succ {d : ℕ} {n r : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) {s : ℕ} (hs : s < d)
    (X : ((k : Fin d) → Fin (n k)) → ℝ) :
    multilinearContract (prefixProjMatrix U (s + 1)) X =
      modeEndo ⟨s, hs⟩ (U ⟨s, hs⟩ * (U ⟨s, hs⟩)ᵀ)
        (multilinearContract (prefixProjMatrix U s) X) := by
  rw [modeEndo_def, multilinearContract_multilinearContract]; congr 1; funext k
  by_cases hk : k = ⟨s, hs⟩
  · subst hk; simp
  · rw [singleModeEndo_ne _ _ hk, Matrix.one_mul]
    by_cases hlt : k.val < s
    · rw [prefixProjMatrix_of_lt U hlt, prefixProjMatrix_of_lt U (Nat.lt_succ_of_lt hlt)]
    · rw [prefixProjMatrix_of_le U (Nat.le_of_not_lt hlt), prefixProjMatrix_of_le U
        (Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (fun h ↦ hk (Fin.ext h.symm))))]

/-- Prefix projector matrix of length `0` is the all-ones identity family across all modes. -/
theorem prefixProjMatrix_zero {d : ℕ} {n r : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) : prefixProjMatrix U 0 = fun _ ↦ 1 :=
  funext fun k ↦ prefixProjMatrix_of_le U (Nat.zero_le k.val)

/-- Every real `d`-way tensor `A` admits an exact orthogonal Tucker decomposition whose core shape
equals `multilinearRank A`. -/
theorem exists_orthogonal_tuckerDecomp_multilinearRank {d : ℕ} {n : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    ∃ T : TuckerDecomp d n (multilinearRank A) ℝ, T.IsOrthogonal ∧ T.eval = A := by
  have hmode : ∀ k : Fin d, ∃ Qk : Matrix (Fin (n k)) (Fin (multilinearRank A k)) ℝ,
      Qk.IsOrthonormalCols ∧ modeEndo k (Qk * Qkᵀ) A = A := fun k ↦ by
    let e := Fintype.equivFin ((j : {j : Fin d // j ≠ k}) → Fin (n j))
    let M := (modeUnfold k A).submatrix (Equiv.refl (Fin (n k))) e.symm
    have hrk : M.rank = multilinearRank A k := by
      simpa [M, multilinearRank_apply] using
        Matrix.rank_submatrix (modeUnfold k A) (Equiv.refl (Fin (n k))) e.symm
    obtain ⟨Q₀, R₀, hQ₀, hM⟩ := exists_real_colSpace_factor M
    let Qk := Q₀.submatrix id (Fin.cast hrk.symm)
    have hQk : Qk.IsOrthonormalCols :=
      isOrthonormalCols_submatrix hQ₀ fun _ _ h ↦
        Fin.ext (by simpa only [Fin.ext_iff, Fin.val_cast] using h)
    have hunf : modeUnfold k A = Qk * R₀.submatrix (Fin.cast hrk.symm) e := by
      ext i rest
      have h1 : modeUnfold k A i rest = M i (e rest) := by simp [M]
      rw [h1, congrFun (congrFun hM i) (e rest), Matrix.mul_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv (finCongr hrk) _ _ fun l ↦ by
        simp only [Qk, Matrix.submatrix_apply, id_eq]
        have hl : Fin.cast hrk.symm (finCongr hrk l) = l := Fin.ext rfl
        rw [hl]
    refine ⟨Qk, hQk, modeUnfold_injective k ?_⟩
    rw [modeUnfold_modeEndo, hunf, Matrix.mul_assoc, ← Matrix.mul_assoc Qkᵀ Qk,
      isOrthonormalCols_iff.mp hQk, Matrix.one_mul]
  choose Q hQ hproj using hmode
  have hall : ∀ (s : ℕ), s ≤ d → multilinearContract (prefixProjMatrix Q s) A = A := by
    intro s hs; induction s with
    | zero => rw [prefixProjMatrix_zero, multilinearContract_one]
    | succ s ih =>
      have hlt : s < d := Nat.lt_of_succ_le hs
      rw [multilinearContract_prefixProjMatrix_succ Q hlt A, ih hlt.le, hproj ⟨s, hlt⟩]
  refine ⟨⟨multilinearContract (fun k ↦ (Q k)ᵀ) A, Q⟩, TuckerDecomp.isOrthogonal_iff.mpr hQ, ?_⟩
  rw [TuckerDecomp.eval_def, multilinearContract_multilinearContract,
    show (fun k ↦ Q k * (Q k)ᵀ) = prefixProjMatrix Q d from
      funext fun k ↦ (prefixProjMatrix_of_lt Q k.isLt).symm]
  exact hall d le_rfl

/-- For any target tuple `r` with `r k ≤ n k`, a real tensor `A` satisfies `multilinearRank A ≤ r`
if and only if `A` admits an exact orthogonal Tucker decomposition of core shape `r`. -/
theorem multilinearRank_le_iff_exists_orthogonal_tuckerDecomp {d : ℕ} {n r : Fin d → ℕ}
    (hr : ∀ k, r k ≤ n k) (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    multilinearRank A ≤ r ↔ ∃ T : TuckerDecomp d n r ℝ, T.IsOrthogonal ∧ T.eval = A := by
  refine ⟨fun hle ↦ ?_, fun ⟨T, _, hT⟩ k ↦ hT ▸ multilinearRank_tuckerDecomp_eval_le T k⟩
  obtain ⟨T₀, hT₀_orth, hT₀_eval⟩ := exists_orthogonal_tuckerDecomp_multilinearRank A
  have hext : ∀ k : Fin d, ∃ (Qk : Matrix (Fin (n k)) (Fin (r k)) ℝ)
      (Ek : Matrix (Fin (r k)) (Fin (multilinearRank A k)) ℝ),
      Qk.IsOrthonormalCols ∧ Ek.IsOrthonormalCols ∧ T₀.factors k = Qk * Ek :=
    fun k ↦ exists_orthonormalCols_extension (hle k) (hr k)
      (TuckerDecomp.isOrthogonal_iff.mp hT₀_orth k)
  choose Q E hQ _ hfac using hext
  exact ⟨T₀.recompress Q E, T₀.isOrthogonal_recompress Q E hQ,
    (T₀.eval_recompress Q E hfac).trans hT₀_eval⟩

end ModeUnfoldAndMultilinearRank

/-! ### 4. Truncated HOSVD, Sequentially Truncated HOSVD, and Best Tucker Approximation -/

section HOSVD

section DefsAndQuasiOptimality
variable {d : ℕ} {n : Fin d → ℕ}

/-- Mode-`k` factor matrix of the truncated HOSVD of `A` at target multilinear rank profile `r`,
selected as a canonical top-`min (r k) (n k)` left singular basis of `modeUnfold k A`. -/
@[expose] noncomputable def hosvdFactor (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ)
    (k : Fin d) : Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ :=
  (exists_isTopLeftSingularBasis (modeUnfold k A)
    (by simpa only [Fintype.card_fin] using Nat.min_le_right (r k) (n k))).choose

/-- `Matrix.hosvdFactor A r k` is a top-`min (r k) (n k)` left singular basis of
`modeUnfold k A`. -/
theorem isTopLeftSingularBasis_hosvdFactor (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) (k : Fin d) :
    (modeUnfold k A).IsTopLeftSingularBasis (min (r k) (n k)) (hosvdFactor A r k) :=
  (exists_isTopLeftSingularBasis (modeUnfold k A)
    (by simpa only [Fintype.card_fin] using Nat.min_le_right (r k) (n k))).choose_spec

/-- Every mode factor `Matrix.hosvdFactor A r k` has orthonormal columns. -/
theorem isOrthonormalCols_hosvdFactor (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) (k : Fin d) : (hosvdFactor A r k).IsOrthonormalCols :=
  ((isTopLeftSingularBasis_def _ _ _).mp (isTopLeftSingularBasis_hosvdFactor A r k)).1

/-- **Truncated Higher-Order Singular Value Decomposition (HOSVD)** of a real order-`d` tensor `A`
at target multilinear rank profile `r`, returning an orthogonal Tucker decomposition of core shape
`fun k ↦ min (r k) (n k)`. -/
@[expose] noncomputable def hosvd (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    TuckerDecomp d n (fun k ↦ min (r k) (n k)) ℝ :=
  ⟨multilinearContract (fun k ↦ (hosvdFactor A r k)ᵀ) A, hosvdFactor A r⟩

/-- Definitional expansion of `Matrix.hosvd`. -/
theorem hosvd_def (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    hosvd A r = ⟨multilinearContract (fun k ↦ (hosvdFactor A r k)ᵀ) A, hosvdFactor A r⟩ := rfl

@[simp, grind =] theorem hosvd_core (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    (hosvd A r).core = multilinearContract (fun k ↦ (hosvdFactor A r k)ᵀ) A := rfl

@[simp, grind =] theorem hosvd_factors (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    (hosvd A r).factors = hosvdFactor A r := rfl

/-- The truncated HOSVD Tucker decomposition `hosvd A r` is orthogonal. -/
theorem isOrthogonal_hosvd (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    (hosvd A r).IsOrthogonal := by
  rw [TuckerDecomp.isOrthogonal_iff, hosvd_factors]; exact isOrthonormalCols_hosvdFactor A r

/-- Evaluating `hosvd A r` coincides with applying the simultaneous orthogonal mode projectors
`hosvdFactor A r k * (hosvdFactor A r k)ᵀ` across all modes `k : Fin d`. -/
theorem hosvd_eval_eq_multilinearContract (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    (hosvd A r).eval =
      multilinearContract (fun k ↦ hosvdFactor A r k * (hosvdFactor A r k)ᵀ) A := by
  rw [TuckerDecomp.eval_def, hosvd_core, hosvd_factors, multilinearContract_multilinearContract]

/-- Mode-`k` squared singular-value tail `∑ j ∈ Finset.Ico (r k) (n k), σ_j(modeUnfold k A) ^ 2`
governing the mode-`k` truncation error of `Matrix.hosvd`. -/
@[expose] noncomputable def hosvdModeTailSq (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) (k : Fin d) : ℝ :=
  ∑ j ∈ Finset.Ico (r k) (n k), (modeUnfold k A).singularValue j ^ 2

/-- Definitional expansion of `Matrix.hosvdModeTailSq`. -/
theorem hosvdModeTailSq_def (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    hosvdModeTailSq A r k =
      ∑ j ∈ Finset.Ico (r k) (n k), (modeUnfold k A).singularValue j ^ 2 := rfl

/-- Nonnegativity of `Matrix.hosvdModeTailSq`. -/
theorem hosvdModeTailSq_nonneg (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    0 ≤ hosvdModeTailSq A r k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma spectralNorm_le_one_of_symm_idempotent {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hsymm : Pᵀ = P) (hidem : P * P = P) : spectralNorm P ≤ 1 := by
  have hsq : spectralNorm P ^ 2 = spectralNorm P := by
    rw [← spectralNorm_transpose_mul_self, hsymm, hidem]
  nlinarith [spectralNorm_nonneg P]

private lemma spectralNorm_prefixProjMatrix_kron_le_one {r : Fin d → ℕ}
    {U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ} (hU : ∀ k, (U k).IsOrthonormalCols)
    (k : Fin d) :
    spectralNorm
      (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ prefixProjMatrix U k.val j.val))ᵀ ≤ 1 := by
  set K := modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ prefixProjMatrix U k.val j.val)
  have hK_symm : Kᵀ = K := by
    dsimp only [K]; rw [modeKronOp_transpose]
    refine congrArg modeKronOp (funext fun j ↦ ?_)
    by_cases hj : j.val.val < k.val
    · simp [prefixProjMatrix_of_lt U hj, Matrix.transpose_mul]
    · simp [prefixProjMatrix_of_le U (not_lt.mp hj)]
  have hK_idem : K * K = K := by
    dsimp only [K]; rw [modeKronOp_mul]
    refine congrArg modeKronOp (funext fun j ↦ ?_)
    by_cases hj : j.val.val < k.val
    · rw [prefixProjMatrix_of_lt U hj, Matrix.mul_assoc,
        ← Matrix.mul_assoc (U j.val)ᵀ (U j.val) (U j.val)ᵀ, isOrthonormalCols_iff.mp (hU j.val),
        Matrix.one_mul]
    · simp [prefixProjMatrix_of_le U (not_lt.mp hj)]
  exact hK_symm ▸ spectralNorm_le_one_of_symm_idempotent hK_symm hK_idem

open scoped Matrix.Norms.Frobenius in
private lemma sq_frobeniusNorm_proj_prefixProjMatrix_le {r : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    {U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ} (hU : ∀ k, (U k).IsOrthonormalCols)
    {s : Fin d → ℕ} (Q : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    ‖(1 - Q k * (Q k)ᵀ) * modeUnfold k (multilinearContract (prefixProjMatrix U k.val) A)‖ ^ 2 ≤
      ‖(1 - Q k * (Q k)ᵀ) * modeUnfold k A‖ ^ 2 := by
  set K := modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ prefixProjMatrix U k.val j.val)
  have hunf_Y : modeUnfold k (multilinearContract (prefixProjMatrix U k.val) A) =
      modeUnfold k A * Kᵀ := by
    dsimp only [K]; rw [modeUnfold_multilinearContract, prefixProjMatrix_of_le U le_rfl,
      Matrix.one_mul]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [hunf_Y, ← Matrix.mul_assoc]
  calc ‖((1 - Q k * (Q k)ᵀ) * modeUnfold k A) * Kᵀ‖
      ≤ ‖(1 - Q k * (Q k)ᵀ) * modeUnfold k A‖ * spectralNorm Kᵀ :=
        frobenius_norm_mul_le_mul_spectralNorm _ _
    _ ≤ ‖(1 - Q k * (Q k)ᵀ) * modeUnfold k A‖ * 1 :=
        mul_le_mul_of_nonneg_left (spectralNorm_prefixProjMatrix_kron_le_one hU k) (norm_nonneg _)
    _ = ‖(1 - Q k * (Q k)ᵀ) * modeUnfold k A‖ := mul_one _

open scoped Matrix.Norms.Frobenius in
private lemma hosvdFactor_residual_sq (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) (k : Fin d) :
    ‖(1 - hosvdFactor A r k * (hosvdFactor A r k)ᵀ) * modeUnfold k A‖ ^ 2 =
      hosvdModeTailSq A r k := by
  rw [(isTopLeftSingularBasis_hosvdFactor A r k).frobenius_norm_one_sub_mul_transpose_mul_sq,
    ← sum_Ico_singularValue_sq_eq_of_min_le (modeUnfold k A) (min (r k) (n k)) (n k)
      (by simpa only [Fintype.card_fin] using min_le_left _ _),
    hosvdModeTailSq_def]
  congr 1; ext j; simp only [Finset.mem_Ico]; omega

/-- **Truncated HOSVD squared Frobenius error bound**:
`frobeniusNorm (A - (hosvd A r).eval) ^ 2 ≤ ∑ k : Fin d, hosvdModeTailSq A r k`. -/
theorem sq_frobeniusNorm_sub_hosvd_eval_le_sum (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    frobeniusNorm (A - (hosvd A r).eval) ^ 2 ≤ ∑ k : Fin d, hosvdModeTailSq A r k := by
  open scoped Matrix.Norms.Frobenius in
  set U := hosvdFactor A r
  have hU : ∀ k : Fin d, (U k).IsOrthonormalCols := isOrthonormalCols_hosvdFactor A r
  rw [hosvd_eval_eq_multilinearContract, sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum hU A]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set Y := multilinearContract (prefixProjMatrix U k.val) A
  rw [← frobeniusNorm_modeUnfold_sq k (Y - modeEndo k (U k * (U k)ᵀ) Y),
    show modeUnfold k (Y - modeEndo k (U k * (U k)ᵀ) Y) = (1 - U k * (U k)ᵀ) * modeUnfold k Y by
      rw [modeUnfold_sub, modeUnfold_modeEndo, Matrix.sub_mul, Matrix.one_mul]]
  exact (sq_frobeniusNorm_proj_prefixProjMatrix_le A hU U k).trans_eq
    (hosvdFactor_residual_sq A r k)

/-- **Truncated HOSVD Frobenius error bound**:
`frobeniusNorm (A - (hosvd A r).eval) ≤ √(∑ k : Fin d, hosvdModeTailSq A r k)`. -/
theorem frobeniusNorm_sub_hosvd_eval_le_sqrt_sum (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    frobeniusNorm (A - (hosvd A r).eval) ≤ Real.sqrt (∑ k : Fin d, hosvdModeTailSq A r k) :=
  Real.le_sqrt_of_sq_le (sq_frobeniusNorm_sub_hosvd_eval_le_sum A r)

private lemma sum_hosvdModeTailSq_le_mul_of_rank_le (A : ((k : Fin d) → Fin (n k)) → ℝ)
    {r : Fin d → ℕ} {B : ((k : Fin d) → Fin (n k)) → ℝ}
    (hB : ∀ k : Fin d, (modeUnfold k B).rank ≤ r k) :
    ∑ k : Fin d, hosvdModeTailSq A r k ≤ (d : ℝ) * frobeniusNorm (A - B) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hmode : ∀ k : Fin d, hosvdModeTailSq A r k ≤ frobeniusNorm (A - B) ^ 2 := fun k ↦ by
    rw [hosvdModeTailSq_def,
      sum_Ico_singularValue_sq_eq_of_min_le (modeUnfold k A) (r k) (n k)
        (by simpa only [Fintype.card_fin] using min_le_left _ _),
      ← frobeniusNorm_modeUnfold_sq k (A - B), modeUnfold_sub]
    exact sum_Ico_singularValue_sq_le_frobenius_norm_sub_sq_of_rank_le (modeUnfold k A) (hB k)
  calc ∑ k : Fin d, hosvdModeTailSq A r k
      ≤ ∑ _k : Fin d, frobeniusNorm (A - B) ^ 2 := Finset.sum_le_sum fun k _ ↦ hmode k
    _ = (d : ℝ) * frobeniusNorm (A - B) ^ 2 := by simp

/-- **De Lathauwer–De Moor–Vandewalle squared quasi-optimality**: for every tensor `B` satisfying
`(modeUnfold k B).rank ≤ r k` for all `k : Fin d`,
`frobeniusNorm (A - (hosvd A r).eval) ^ 2 ≤ d * frobeniusNorm (A - B) ^ 2`. -/
theorem sq_frobeniusNorm_sub_hosvd_eval_le_mul_of_rank_le
    (A : ((k : Fin d) → Fin (n k)) → ℝ) {r : Fin d → ℕ} {B : ((k : Fin d) → Fin (n k)) → ℝ}
    (hB : ∀ k : Fin d, (modeUnfold k B).rank ≤ r k) :
    frobeniusNorm (A - (hosvd A r).eval) ^ 2 ≤ (d : ℝ) * frobeniusNorm (A - B) ^ 2 :=
  (sq_frobeniusNorm_sub_hosvd_eval_le_sum A r).trans (sum_hosvdModeTailSq_le_mul_of_rank_le A hB)

/-- **De Lathauwer–De Moor–Vandewalle `√d`-quasi-optimality** against any tensor `B` with mode
unfolding ranks bounded by `r`:
`frobeniusNorm (A - (hosvd A r).eval) ≤ √d * frobeniusNorm (A - B)`. -/
theorem frobeniusNorm_sub_hosvd_eval_le_sqrt_mul_of_rank_le
    (A : ((k : Fin d) → Fin (n k)) → ℝ) {r : Fin d → ℕ} {B : ((k : Fin d) → Fin (n k)) → ℝ}
    (hB : ∀ k : Fin d, (modeUnfold k B).rank ≤ r k) :
    frobeniusNorm (A - (hosvd A r).eval) ≤ Real.sqrt d * frobeniusNorm (A - B) := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (frobeniusNorm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact sq_frobeniusNorm_sub_hosvd_eval_le_mul_of_rank_le A hB

/-- Every mode-`k` unfolding of `T.eval` for `T : TuckerDecomp d n r R` over a commutative semiring
satisfying `StrongRankCondition` has matrix rank at most `r k`. -/
theorem TuckerDecomp.rank_modeUnfold_eval_le {r : Fin d → ℕ} {R : Type*}
    [CommSemiring R] [StrongRankCondition R] (T : TuckerDecomp d n r R) (k : Fin d) :
    (modeUnfold k T.eval).rank ≤ r k := by
  rw [TuckerDecomp.eval_def, modeUnfold_multilinearContract, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left (T.factors k) _).trans
    (by simpa only [Fintype.card_fin] using (T.factors k).rank_le_card_width)

/-- **De Lathauwer–De Moor–Vandewalle `√d`-quasi-optimality for Tucker decompositions**:
for every `T : TuckerDecomp d n r ℝ`,
`frobeniusNorm (A - (hosvd A r).eval) ≤ √d * frobeniusNorm (A - T.eval)`. -/
theorem frobeniusNorm_sub_hosvd_eval_le_sqrt_mul_of_tucker
    (A : ((k : Fin d) → Fin (n k)) → ℝ) {r : Fin d → ℕ} (T : TuckerDecomp d n r ℝ) :
    frobeniusNorm (A - (hosvd A r).eval) ≤ Real.sqrt d * frobeniusNorm (A - T.eval) :=
  frobeniusNorm_sub_hosvd_eval_le_sqrt_mul_of_rank_le A T.rank_modeUnfold_eval_le

end DefsAndQuasiOptimality

section SequentiallyTruncatedHOSVD
variable {d : ℕ} {n : Fin d → ℕ}

private noncomputable def seqHosvdStage (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    ℕ → ((k : Fin d) → Fin (n k)) → ℝ
  | 0 => A
  | s + 1 =>
    if hs : s < d then
      let Us := hosvdFactor (seqHosvdStage A r s) r ⟨s, hs⟩
      modeEndo ⟨s, hs⟩ (Us * Usᵀ) (seqHosvdStage A r s)
    else seqHosvdStage A r s

/-- Mode-`k` factor matrix of the Sequentially Truncated HOSVD (ST-HOSVD) of `A` at target
multilinear rank profile `r`, extracted as a canonical top-`min (r k) (n k)` left singular basis
of `modeUnfold k` of the tensor already projected on modes `j < k`. -/
noncomputable def seqHosvdFactor (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) (k : Fin d) : Matrix (Fin (n k)) (Fin (min (r k) (n k))) ℝ :=
  hosvdFactor (seqHosvdStage A r k.val) r k

private lemma seqHosvdStage_eq_prefixProjMatrix (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) {s : ℕ} (hs : s ≤ d) :
    seqHosvdStage A r s = multilinearContract (prefixProjMatrix (seqHosvdFactor A r) s) A := by
  induction s with
  | zero => rw [prefixProjMatrix_zero, multilinearContract_one]; rfl
  | succ s ih =>
    have hlt : s < d := Nat.lt_of_succ_le hs
    rw [multilinearContract_prefixProjMatrix_succ (seqHosvdFactor A r) hlt A, ← ih hlt.le]
    simp [seqHosvdStage, hlt, seqHosvdFactor]

/-- **Sequentially Truncated Higher-Order Singular Value Decomposition (ST-HOSVD)** of a real
order-`d` tensor `A` at target multilinear rank profile `r`, extracting each mode-`k` factor from
the mode-`k` unfolding of the tensor already projected on modes `j < k`. -/
@[expose] noncomputable def seqTruncatedHOSVD (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) : TuckerDecomp d n (fun k ↦ min (r k) (n k)) ℝ :=
  ⟨multilinearContract (fun k ↦ (seqHosvdFactor A r k)ᵀ) A, seqHosvdFactor A r⟩

/-- Definitional expansion of `Matrix.seqTruncatedHOSVD`. -/
theorem seqTruncatedHOSVD_def (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    seqTruncatedHOSVD A r =
      ⟨multilinearContract (fun k ↦ (seqHosvdFactor A r k)ᵀ) A, seqHosvdFactor A r⟩ := rfl

@[simp, grind =] theorem seqTruncatedHOSVD_core (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    (seqTruncatedHOSVD A r).core =
      multilinearContract (fun k ↦ ((seqTruncatedHOSVD A r).factors k)ᵀ) A := rfl

@[simp, grind =] theorem seqTruncatedHOSVD_factors_eq (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) : (seqTruncatedHOSVD A r).factors = seqHosvdFactor A r := rfl

/-- Recursive characterization of `Matrix.seqHosvdFactor A r k` in terms of `hosvdFactor` applied
to the prefix-projected tensor at stage `k`. -/
theorem seqHosvdFactor_eq (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    seqHosvdFactor A r k =
      hosvdFactor (multilinearContract (prefixProjMatrix (seqHosvdFactor A r) k.val) A) r k := by
  dsimp [seqHosvdFactor]; rw [seqHosvdStage_eq_prefixProjMatrix A r k.isLt.le]

/-- Recursive mode-by-mode characterization of the factors of `Matrix.seqTruncatedHOSVD`. -/
theorem seqTruncatedHOSVD_factors (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ)
    (k : Fin d) :
    (seqTruncatedHOSVD A r).factors k =
      hosvdFactor (multilinearContract (prefixProjMatrix (seqTruncatedHOSVD A r).factors k.val) A)
        r k :=
  seqHosvdFactor_eq A r k

/-- `Matrix.seqHosvdFactor A r k` is a top-`min (r k) (n k)` left singular basis of `modeUnfold k`
of the prefix-projected tensor at stage `k`. -/
theorem isTopLeftSingularBasis_seqHosvdFactor (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) (k : Fin d) :
    (modeUnfold k (multilinearContract
      (prefixProjMatrix (seqHosvdFactor A r) k.val) A)).IsTopLeftSingularBasis
      (min (r k) (n k)) (seqHosvdFactor A r k) := by
  rw [← seqHosvdStage_eq_prefixProjMatrix A r k.isLt.le]
  exact isTopLeftSingularBasis_hosvdFactor (seqHosvdStage A r k.val) r k

/-- Every mode factor `Matrix.seqHosvdFactor A r k` has orthonormal columns. -/
theorem isOrthonormalCols_seqHosvdFactor (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) (k : Fin d) : (seqHosvdFactor A r k).IsOrthonormalCols :=
  ((isTopLeftSingularBasis_def _ _ _).mp (isTopLeftSingularBasis_seqHosvdFactor A r k)).1

/-- The ST-HOSVD Tucker decomposition `seqTruncatedHOSVD A r` is orthogonal. -/
theorem isOrthogonal_seqTruncatedHOSVD (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    (seqTruncatedHOSVD A r).IsOrthogonal := by
  rw [TuckerDecomp.isOrthogonal_iff, seqTruncatedHOSVD_factors_eq]
  exact isOrthonormalCols_seqHosvdFactor A r

/-- Evaluating `seqTruncatedHOSVD A r` coincides with applying the simultaneous orthogonal mode
projectors `seqHosvdFactor A r k * (seqHosvdFactor A r k)ᵀ` across all modes `k : Fin d`. -/
theorem seqTruncatedHOSVD_eval_eq_multilinearContract (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    (seqTruncatedHOSVD A r).eval =
      multilinearContract (fun k ↦ seqHosvdFactor A r k * (seqHosvdFactor A r k)ᵀ) A := by
  rw [TuckerDecomp.eval_def, seqTruncatedHOSVD_core, seqTruncatedHOSVD_factors_eq,
    multilinearContract_multilinearContract]

/-- **ST-HOSVD squared Frobenius error bound** (Vannieuwenhoven–Vandebril–Meerbergen):
`frobeniusNorm (A - (seqTruncatedHOSVD A r).eval) ^ 2 ≤ ∑ k : Fin d, hosvdModeTailSq A r k`. -/
theorem sq_frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_sum (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    frobeniusNorm (A - (seqTruncatedHOSVD A r).eval) ^ 2 ≤ ∑ k : Fin d, hosvdModeTailSq A r k := by
  open scoped Matrix.Norms.Frobenius in
  set U := seqHosvdFactor A r
  have hU : ∀ k : Fin d, (U k).IsOrthonormalCols := isOrthonormalCols_seqHosvdFactor A r
  rw [seqTruncatedHOSVD_eval_eq_multilinearContract,
    sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum hU A]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set Y := multilinearContract (prefixProjMatrix U k.val) A
  rw [← frobeniusNorm_modeUnfold_sq k (Y - modeEndo k (U k * (U k)ᵀ) Y),
    show modeUnfold k (Y - modeEndo k (U k * (U k)ᵀ) Y) = (1 - U k * (U k)ᵀ) * modeUnfold k Y by
      rw [modeUnfold_sub, modeUnfold_modeEndo, Matrix.sub_mul, Matrix.one_mul]]
  exact ((isTopLeftSingularBasis_seqHosvdFactor A r k).le_frobenius_norm_one_sub_proj_mul_sq
    (isOrthonormalCols_hosvdFactor A r k)).trans
    ((sq_frobeniusNorm_proj_prefixProjMatrix_le A hU (hosvdFactor A r) k).trans_eq
      (hosvdFactor_residual_sq A r k))

/-- **ST-HOSVD Frobenius error bound**:
`frobeniusNorm (A - (seqTruncatedHOSVD A r).eval) ≤ √(∑ k : Fin d, hosvdModeTailSq A r k)`. -/
theorem frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_sqrt_sum (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (r : Fin d → ℕ) :
    frobeniusNorm (A - (seqTruncatedHOSVD A r).eval) ≤
      Real.sqrt (∑ k : Fin d, hosvdModeTailSq A r k) :=
  Real.le_sqrt_of_sq_le (sq_frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_sum A r)

/-- **ST-HOSVD squared `d`-quasi-optimality**: for every tensor `B` satisfying
`(modeUnfold k B).rank ≤ r k` for all `k : Fin d`,
`frobeniusNorm (A - (seqTruncatedHOSVD A r).eval) ^ 2 ≤ d * frobeniusNorm (A - B) ^ 2`. -/
theorem sq_frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_mul_of_rank_le
    (A : ((k : Fin d) → Fin (n k)) → ℝ) {r : Fin d → ℕ} {B : ((k : Fin d) → Fin (n k)) → ℝ}
    (hB : ∀ k : Fin d, (modeUnfold k B).rank ≤ r k) :
    frobeniusNorm (A - (seqTruncatedHOSVD A r).eval) ^ 2 ≤ (d : ℝ) * frobeniusNorm (A - B) ^ 2 :=
  (sq_frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_sum A r).trans
    (sum_hosvdModeTailSq_le_mul_of_rank_le A hB)

/-- **ST-HOSVD `√d`-quasi-optimality** against any tensor `B` with mode unfolding ranks bounded
by `r`: `frobeniusNorm (A - (seqTruncatedHOSVD A r).eval) ≤ √d * frobeniusNorm (A - B)`. -/
theorem frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_sqrt_mul_of_rank_le
    (A : ((k : Fin d) → Fin (n k)) → ℝ) {r : Fin d → ℕ} {B : ((k : Fin d) → Fin (n k)) → ℝ}
    (hB : ∀ k : Fin d, (modeUnfold k B).rank ≤ r k) :
    frobeniusNorm (A - (seqTruncatedHOSVD A r).eval) ≤ Real.sqrt d * frobeniusNorm (A - B) := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (frobeniusNorm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact sq_frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_mul_of_rank_le A hB

/-- **ST-HOSVD `√d`-quasi-optimality for Tucker decompositions**: for every
`T : TuckerDecomp d n r ℝ`,
`frobeniusNorm (A - (seqTruncatedHOSVD A r).eval) ≤ √d * frobeniusNorm (A - T.eval)`. -/
theorem frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_sqrt_mul_of_tucker
    (A : ((k : Fin d) → Fin (n k)) → ℝ) {r : Fin d → ℕ} (T : TuckerDecomp d n r ℝ) :
    frobeniusNorm (A - (seqTruncatedHOSVD A r).eval) ≤ Real.sqrt d * frobeniusNorm (A - T.eval) :=
  frobeniusNorm_sub_seqTruncatedHOSVD_eval_le_sqrt_mul_of_rank_le A T.rank_modeUnfold_eval_le

end SequentiallyTruncatedHOSVD

section BestTuckerExistence
variable {d : ℕ} {n : Fin d → ℕ}

private lemma isCompact_stiefel (m s : ℕ) :
    IsCompact {M : Matrix (Fin m) (Fin s) ℝ | M.IsOrthonormalCols} := by
  let cube : Set (Matrix (Fin m) (Fin s) ℝ) :=
    Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin s ↦ Set.Icc (-1 : ℝ) 1
  have hcube : IsCompact cube :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hgram_cont : Continuous (fun M : Matrix (Fin m) (Fin s) ℝ ↦ Mᵀ * M) := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  have hclosed : IsClosed {M : Matrix (Fin m) (Fin s) ℝ | M.IsOrthonormalCols} := by
    rw [show {M : Matrix (Fin m) (Fin s) ℝ | M.IsOrthonormalCols} =
      {M : Matrix (Fin m) (Fin s) ℝ | Mᵀ * M = 1} by ext M; exact isOrthonormalCols_iff]
    exact isClosed_eq hgram_cont continuous_const
  refine IsCompact.of_isClosed_subset hcube hclosed fun M hM i _ j _ ↦ ?_
  have hgram := congrFun (congrFun (isOrthonormalCols_iff.mp hM) j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte, ← sq] at hgram
  have hsq : M i j ^ 2 ≤ 1 := hgram ▸ Finset.single_le_sum (f := fun l : Fin m ↦ M l j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact abs_le.mp (by simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_one] using Real.sqrt_le_sqrt hsq)

private lemma exists_padded_orthonormalCols {m s t : ℕ} (hst : s ≤ t) (htm : t ≤ m)
    {Q : Matrix (Fin m) (Fin s) ℝ} (hQ : Q.IsOrthonormalCols) :
    ∃ W : Matrix (Fin m) (Fin t) ℝ,
      W.IsOrthonormalCols ∧ ∀ (i : Fin m) (j : Fin s), W i (Fin.castLE hst j) = Q i j := by
  obtain ⟨Q_perp, hQp, hQQp, _⟩ := exists_isOrthonormalCols_compl hQ
  let Q_ext : Matrix (Fin m) (Fin (t - s)) ℝ :=
    Q_perp.submatrix id (Fin.castLE (by omega : t - s ≤ m - s))
  let W : Matrix (Fin m) (Fin t) ℝ :=
    (concatCols Q Q_ext).submatrix id (Fin.cast (Nat.add_sub_of_le hst).symm)
  refine ⟨W, ?_, fun i j ↦ concatCols_apply_lt Q Q_ext i j.isLt⟩
  rw [isOrthonormalCols_iff]; ext a b
  simp only [W, Matrix.mul_apply, Matrix.transpose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  by_cases ha : a.val < s <;> by_cases hb : b.val < s
  · have h1 := congrFun (congrFun (isOrthonormalCols_iff.mp hQ) ⟨a.val, ha⟩) ⟨b.val, hb⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] at h1 ⊢
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [concatCols_apply_lt _ _ _ ha, concatCols_apply_lt _ _ _ hb]; rfl).trans h1
  · have h0 := congrFun (congrFun hQQp ⟨a.val, ha⟩) ⟨b.val - s, by have := b.isLt; omega⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h0
    rw [ite_eq_right_iff.mpr fun h ↦ by subst h; exact absurd ha hb]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [concatCols_apply_lt _ _ _ ha, concatCols_apply_ge _ _ _ (not_lt.mp hb)]; rfl).trans h0
  · have h0 := congrFun (congrFun hQQp ⟨b.val, hb⟩) ⟨a.val - s, by have := a.isLt; omega⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h0
    rw [ite_eq_right_iff.mpr fun h ↦ by subst h; exact absurd hb ha]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [concatCols_apply_ge _ _ _ (not_lt.mp ha), concatCols_apply_lt _ _ _ hb]
      exact mul_comm _ _).trans h0
  · have h1 := congrFun (congrFun (isOrthonormalCols_iff.mp hQp)
        ⟨a.val - s, by have := a.isLt; omega⟩) ⟨b.val - s, by have := b.isLt; omega⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] at h1 ⊢
    have hiff : a.val - s = b.val - s ↔ a.val = b.val := by
      have := not_lt.mp ha; have := not_lt.mp hb; omega
    simp only [← hiff]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [concatCols_apply_ge _ _ _ (not_lt.mp ha), concatCols_apply_ge _ _ _ (not_lt.mp hb)]
      rfl).trans h1

private lemma frobeniusNorm_sub_proj_le_of_isOrthonormalCols {s : Fin d → ℕ}
    (A : ((k : Fin d) → Fin (n k)) → ℝ) {W : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ}
    (hW : ∀ k : Fin d, (W k).IsOrthonormalCols) (G : ((k : Fin d) → Fin (s k)) → ℝ) :
    frobeniusNorm (A - multilinearContract (fun k ↦ W k * (W k)ᵀ) A) ≤
      frobeniusNorm (A - multilinearContract W G) := by
  set G₀ := multilinearContract (fun k ↦ (W k)ᵀ) A
  set P := multilinearContract W G₀
  rw [show multilinearContract (fun k ↦ W k * (W k)ᵀ) A = P by
    dsimp only [P, G₀]; rw [multilinearContract_multilinearContract]]
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  have hsplit : A - multilinearContract W G = (A - P) + multilinearContract W (G₀ - G) := by
    dsimp only [P]; rw [multilinearContract_sub]; abel
  have horth : frobeniusInner (A - P) (multilinearContract W (G₀ - G)) = 0 := by
    rw [frobeniusInner_comm, frobeniusInner_multilinearContract_left, multilinearContract_sub]
    have hWP : multilinearContract (fun k ↦ (W k)ᵀ) P = G₀ := by
      dsimp only [P, G₀]; rw [multilinearContract_multilinearContract,
        show (fun k ↦ (W k)ᵀ * W k) = fun _ ↦ 1 from funext fun k ↦ isOrthonormalCols_iff.mp (hW k),
        multilinearContract_one]
    rw [hWP, sub_self, frobeniusInner_zero_right]
  have horth' : frobeniusInner (multilinearContract W (G₀ - G)) (A - P) = 0 := by
    rw [frobeniusInner_comm, horth]
  have hpyth : frobeniusNorm (A - multilinearContract W G) ^ 2 =
      frobeniusNorm (A - P) ^ 2 + frobeniusNorm (multilinearContract W (G₀ - G)) ^ 2 := by
    rw [hsplit, sq_frobeniusNorm, frobeniusInner_add_left, frobeniusInner_add_right,
      frobeniusInner_add_right, horth, horth', ← sq_frobeniusNorm, ← sq_frobeniusNorm]; ring
  linarith [sq_nonneg (frobeniusNorm (multilinearContract W (G₀ - G)))]

/-- **Existence of a global best Tucker approximation**: for any tensor `A` and target multilinear
rank profile `r`, there exists an orthogonal Tucker decomposition `T_opt` of core shape
`fun k ↦ min (r k) (n k)` minimizing `frobeniusNorm (A - T.eval)` over all
`T : TuckerDecomp d n r ℝ`. -/
theorem exists_best_tuckerDecomp (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    ∃ T_opt : TuckerDecomp d n (fun k ↦ min (r k) (n k)) ℝ,
      T_opt.IsOrthogonal ∧
        ∀ T : TuckerDecomp d n r ℝ,
          frobeniusNorm (A - T_opt.eval) ≤ frobeniusNorm (A - T.eval) := by
  let r' : Fin d → ℕ := fun k ↦ min (r k) (n k)
  let S : Set ((k : Fin d) → Matrix (Fin (n k)) (Fin (r' k)) ℝ) :=
    Set.pi Set.univ fun k : Fin d ↦ {M : Matrix (Fin (n k)) (Fin (r' k)) ℝ | M.IsOrthonormalCols}
  have hS_compact : IsCompact S := isCompact_univ_pi fun k ↦ isCompact_stiefel (n k) (r' k)
  have hS_nonempty : S.Nonempty := ⟨hosvdFactor A r, fun k _ ↦ isOrthonormalCols_hosvdFactor A r k⟩
  let obj : ((k : Fin d) → Matrix (Fin (n k)) (Fin (r' k)) ℝ) → ℝ :=
    fun W ↦ frobeniusNorm (A - multilinearContract (fun k ↦ W k * (W k)ᵀ) A)
  have hobj_cont : Continuous obj := by
    have hsum_cont : ∀ {α : Type} (s : Finset α)
        (g : α → ((k : Fin d) → Matrix (Fin (n k)) (Fin (r' k)) ℝ) → ℝ),
        (∀ a ∈ s, Continuous (g a)) → Continuous (fun W ↦ ∑ a ∈ s, g a W) := by
      intro α s g hg; classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
    have hcoord : ∀ i : (k : Fin d) → Fin (n k),
        Continuous (fun W : (k : Fin d) → Matrix (Fin (n k)) (Fin (r' k)) ℝ ↦
          (A - multilinearContract (fun k ↦ W k * (W k)ᵀ) A) i) := fun i ↦ by
      simp only [Pi.sub_apply, multilinearContract_apply, Matrix.mul_apply, Matrix.transpose_apply]
      fun_prop
    dsimp only [obj]; simp_rw [frobeniusNorm_def, frobeniusInner_def]
    exact Real.continuous_sqrt.comp (hsum_cont Finset.univ _ fun i _ ↦ (hcoord i).mul (hcoord i))
  obtain ⟨W_opt, hW_opt_mem, hW_min⟩ :=
    hS_compact.exists_isMinOn hS_nonempty hobj_cont.continuousOn
  have hW_opt : ∀ k : Fin d, (W_opt k).IsOrthonormalCols := fun k ↦ hW_opt_mem k (Set.mem_univ k)
  let T_opt : TuckerDecomp d n r' ℝ := ⟨multilinearContract (fun k ↦ (W_opt k)ᵀ) A, W_opt⟩
  have hT_opt_eval : T_opt.eval = multilinearContract (fun k ↦ W_opt k * (W_opt k)ᵀ) A := by
    rw [TuckerDecomp.eval_def, multilinearContract_multilinearContract]
  refine ⟨T_opt, TuckerDecomp.isOrthogonal_iff.mpr hW_opt, fun T ↦ ?_⟩
  obtain ⟨T₁, hT₁_orth, hT₁_eval⟩ := T.exists_orthogonal_recompress
  have hs_le : ∀ k : Fin d, (T.factors k).rank ≤ r' k := fun k ↦
    le_min (by simpa only [Fintype.card_fin] using (T.factors k).rank_le_card_width)
      (by simpa only [Fintype.card_fin] using (T.factors k).rank_le_card_height)
  choose W hW hW_pad using fun k : Fin d ↦
    exists_padded_orthonormalCols (hs_le k) (Nat.min_le_right (r k) (n k))
      (TuckerDecomp.isOrthogonal_iff.mp hT₁_orth k)
  let G_pad : ((k : Fin d) → Fin (r' k)) → ℝ := fun idx ↦
    if h : ∀ k : Fin d, (idx k).val < (T.factors k).rank then T₁.core (fun k ↦ ⟨(idx k).val, h k⟩)
    else 0
  have hpad_eval : multilinearContract W G_pad = T₁.eval := by
    ext i; rw [multilinearContract_apply, TuckerDecomp.eval_apply]
    let emb : ((k : Fin d) → Fin (T.factors k).rank) → ((k : Fin d) → Fin (r' k)) :=
      fun idx k ↦ Fin.castLE (hs_le k) (idx k)
    have hemb_inj : Function.Injective emb := fun a b hab ↦ funext fun k ↦
      Fin.castLE_injective (hs_le k) (congrFun hab k)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h)]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hG : G_pad (emb idx) = T₁.core idx := by simp [G_pad, emb]
      rw [hG]; congr 1; exact Finset.prod_congr rfl fun k _ ↦ hW_pad k (i k) (idx k)
    · intro idx _ hnot
      have hnotlt : ¬ ∀ k : Fin d, (idx k).val < (T.factors k).rank := fun hlt ↦
        hnot (Finset.mem_image.mpr
          ⟨fun k ↦ ⟨(idx k).val, hlt k⟩, Finset.mem_univ _, funext fun k ↦ Fin.ext rfl⟩)
      have hG0 : G_pad idx = 0 := by simp [G_pad, hnotlt]
      rw [hG0, mul_zero]
  rw [hT_opt_eval, ← hT₁_eval, ← hpad_eval]
  exact (hW_min fun k _ ↦ hW k).trans (frobeniusNorm_sub_proj_le_of_isOrthonormalCols A hW G_pad)

end BestTuckerExistence

/-! ### 5. Concrete `d = 3` and `2 × 2` Truncation Witnesses -/

section Witnesses

/-- Concrete `2 × 2 × 2` (`d = 3`) sharpness witness: there exist a tensor `A` and a rank profile
`r` for which the mode-`0` and mode-`1` singular-value tails vanish (`hosvdModeTailSq A r 0 = 0`
and `hosvdModeTailSq A r 1 = 0`), while truncating the final mode `k = 2` forces a strictly
positive HOSVD approximation error `0 < frobeniusNorm (A - (hosvd A r).eval)`. -/
theorem exists_three_mode_hosvd_last_mode_pos :
    ∃ (A : ((k : Fin 3) → Fin (![2, 2, 2] k)) → ℝ) (r : Fin 3 → ℕ),
      hosvdModeTailSq A r 0 = 0 ∧
      hosvdModeTailSq A r 1 = 0 ∧
      0 < frobeniusNorm (A - (hosvd A r).eval) := by
  let n : Fin 3 → ℕ := ![2, 2, 2]
  let r : Fin 3 → ℕ := ![1, 2, 1]
  let A : ((k : Fin 3) → Fin (n k)) → ℝ :=
    fun i ↦ if (i 0 : ℕ) = 0 ∧ (i 1 : ℕ) = (i 2 : ℕ) then 1 else 0
  refine ⟨A, r, ?_, ?_, ?_⟩
  · rw [hosvdModeTailSq_def]
    have hrank0 : (modeUnfold (0 : Fin 3) A).rank ≤ 1 := by
      let P : Matrix (Fin (n 0)) (Fin 1) ℝ := Matrix.of fun i _ ↦ if (i : ℕ) = 0 then 1 else 0
      let Q : Matrix (Fin 1) ((j : {j : Fin 3 // j ≠ 0}) → Fin (n j)) ℝ :=
        Matrix.of fun _ rest ↦
          if (rest ⟨1, by decide⟩ : ℕ) = (rest ⟨2, by decide⟩ : ℕ) then 1 else 0
      have hfac : modeUnfold (0 : Fin 3) A = P * Q := by
        ext i rest; rw [modeUnfold_apply, Matrix.mul_apply, Fin.sum_univ_one]
        simp only [P, Q, A, Matrix.of_apply, ↓reduceDIte]
        by_cases hi : (i : ℕ) = 0 <;> simp [hi]
      rw [hfac]; exact (Matrix.rank_mul_le_left P Q).trans
        (by simpa only [Fintype.card_fin] using P.rank_le_card_width)
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [singularValue_eq_zero_of_rank_le (hrank0.trans (Finset.mem_Ico.mp hj).1),
      zero_pow two_ne_zero]
  · rw [hosvdModeTailSq_def, show Finset.Ico (r 1) (n 1) = ∅ by simp [r, n], Finset.sum_empty]
  · refine lt_of_le_of_ne (frobeniusNorm_nonneg _) fun hzero ↦ ?_
    have heq : A = (hosvd A r).eval := sub_eq_zero.mp ((frobeniusNorm_eq_zero _).mp hzero.symm)
    have hrank_le : (modeUnfold (2 : Fin 3) A).rank ≤ 1 :=
      heq ▸ (hosvd A r).rank_modeUnfold_eval_le 2
    let col : Fin (n 2) → (j : {j : Fin 3 // j ≠ 2}) → Fin (n j)
      | _, ⟨⟨0, _⟩, _⟩ => ⟨0, by simp [n]⟩
      | c, ⟨⟨1, _⟩, _⟩ => ⟨c.val, c.isLt⟩
      | _, ⟨⟨2, _⟩, hj⟩ => absurd rfl hj
    let E : Matrix ((j : {j : Fin 3 // j ≠ 2}) → Fin (n j)) (Fin (n 2)) ℝ :=
      Matrix.of fun rest c ↦ if rest = col c then 1 else 0
    have hmul : modeUnfold (2 : Fin 3) A * E = (1 : Matrix (Fin (n 2)) (Fin (n 2)) ℝ) := by
      ext i c
      rw [Matrix.mul_apply, Finset.sum_eq_single (col c)
        (fun rest _ hne ↦ by simp [E, hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      have h02 : ¬ ((0 : Fin 3) = 2) := by decide
      have h12 : ¬ ((1 : Fin 3) = 2) := by decide
      simp only [E, modeUnfold_apply, Matrix.of_apply, ↓reduceIte, mul_one, A, h02, h12,
        ↓reduceDIte]
      have hc0 : (col c ⟨0, h02⟩ : ℕ) = 0 := rfl
      have hc1 : (col c ⟨1, h12⟩ : ℕ) = c.val := rfl
      rw [hc0, hc1]; simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
    have hrank_two : 2 ≤ (modeUnfold (2 : Fin 3) A).rank := by
      calc 2 = Fintype.card (Fin (n 2)) := (Fintype.card_fin (n 2)).symm
        _ = (1 : Matrix (Fin (n 2)) (Fin (n 2)) ℝ).rank := Matrix.rank_one.symm
        _ = (modeUnfold (2 : Fin 3) A * E).rank := by rw [hmul]
        _ ≤ (modeUnfold (2 : Fin 3) A).rank := Matrix.rank_mul_le_left _ _
    omega

/-- Sequentially truncated HOSVD of `idTensorFinTwo` at rank `![1, 1]` achieves exact Frobenius
approximation error `1`. -/
theorem frobeniusNorm_sub_seqTruncatedHOSVD_idTensorFinTwo :
    frobeniusNorm (idTensorFinTwo - (seqTruncatedHOSVD idTensorFinTwo ![1, 1]).eval) = 1 := by
  let U := seqHosvdFactor idTensorFinTwo ![1, 1]
  have hU : ∀ k : Fin 2, (U k).IsOrthonormalCols :=
    isOrthonormalCols_seqHosvdFactor idTensorFinTwo ![1, 1]
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) zero_le_one).mp ?_
  rw [seqTruncatedHOSVD_eval_eq_multilinearContract,
    sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum hU idTensorFinTwo, Fin.sum_univ_two]
  let U0 : Matrix (Fin 2) (Fin 1) ℝ := U 0
  let w : (k : Fin 2) → Fin (![2, 2] k) → ℝ :=
    fun k a ↦ U0 ⟨a.val, by fin_cases k <;> exact a.isLt⟩ 0
  have hmode0 : modeEndo (0 : Fin 2) (U 0 * (U 0)ᵀ) idTensorFinTwo = outerProd w := by
    ext x
    rw [modeEndo_apply, outerProd_apply, Fin.prod_univ_two]
    have hx0 : (x 0).val < 2 := (x 0).isLt
    have hx1 : (x 1).val < 2 := (x 1).isLt
    let a : Fin 2 := ⟨(x 0).val, hx0⟩
    let b : Fin 2 := ⟨(x 1).val, hx1⟩
    let c : Fin (![2, 2] 0) := ⟨b.val, hx1⟩
    have hc : Function.update x (0 : Fin 2) c 0 = c := Function.update_self (0 : Fin 2) c x
    have hc1 : Function.update x (0 : Fin 2) c 1 = x 1 :=
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) c x
    have hsum : ∑ s : Fin (![2, 2] 0),
        (U 0 * (U 0)ᵀ) (x 0) s * idTensorFinTwo (Function.update x 0 s) =
        (U 0 * (U 0)ᵀ) (x 0) c * idTensorFinTwo (Function.update x 0 c) := by
      refine Finset.sum_eq_single c (fun s _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hs0 : Function.update x (0 : Fin 2) s 0 = s := Function.update_self (0 : Fin 2) s x
      have hs1 : Function.update x (0 : Fin 2) s 1 = x 1 :=
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) s x
      have hne' :
          (Function.update x (0 : Fin 2) s 0 : ℕ) ≠ (Function.update x (0 : Fin 2) s 1 : ℕ) := by
        rw [hs0, hs1]; exact fun h ↦ hne (Fin.ext h)
      rw [idTensorFinTwo_apply]; split_ifs with heq
      · exact absurd heq hne'
      · exact mul_zero _
    rw [hsum, idTensorFinTwo_apply]; split_ifs with heq
    · rw [mul_one]
      change (U0 * U0ᵀ) a b = U0 a 0 * U0 b 0
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
    · exact absurd (by rw [hc, hc1]) heq
  have hterm0 :
      frobeniusNorm (multilinearContract (prefixProjMatrix U (0 : Fin 2).val) idTensorFinTwo -
        modeEndo 0 (U 0 * (U 0)ᵀ)
          (multilinearContract (prefixProjMatrix U (0 : Fin 2).val) idTensorFinTwo)) ^ 2 = 1 := by
    change frobeniusNorm (multilinearContract (prefixProjMatrix U 0) idTensorFinTwo -
      modeEndo 0 (U 0 * (U 0)ᵀ)
        (multilinearContract (prefixProjMatrix U 0) idTensorFinTwo)) ^ 2 = 1
    rw [prefixProjMatrix_zero, multilinearContract_one, hmode0, sq_frobeniusNorm,
      frobeniusInner_def]
    let e : ((k : Fin 2) → Fin (![2, 2] k)) ≃ Fin 2 × Fin 2 :=
      { toFun := fun i ↦ (i 0, i 1)
        invFun := fun p k ↦ match k with | 0 => p.1 | 1 => p.2
        left_inv := fun i ↦ by funext k; fin_cases k <;> rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.sum_comp]
    have heval : ∀ a b : Fin 2, (idTensorFinTwo - outerProd w) (e.symm (a, b)) =
        (if (a : ℕ) = (b : ℕ) then (1 : ℝ) else 0) - U0 a 0 * U0 b 0 := fun a b ↦ by
      have he0 : (e.symm (a, b) 0 : ℕ) = (a : ℕ) := rfl
      have he1 : (e.symm (a, b) 1 : ℕ) = (b : ℕ) := rfl
      have hw0 : w 0 (e.symm (a, b) 0) = U0 a 0 := congrArg (fun x ↦ U0 x 0) (Fin.ext rfl)
      have hw1 : w 1 (e.symm (a, b) 1) = U0 b 0 := congrArg (fun x ↦ U0 x 0) (Fin.ext rfl)
      rw [Pi.sub_apply, idTensorFinTwo_apply, outerProd_apply, Fin.prod_univ_two, he0, he1,
        hw0, hw1]
    have hcol : U0 0 0 * U0 0 0 + U0 1 0 * U0 1 0 = 1 := by
      have h00 : (U0ᵀ * U0) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
        congrFun (congrFun (isOrthonormalCols_iff.mp (hU 0)) (0 : Fin 1)) (0 : Fin 1)
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
        Fin.sum_univ_two] using h00
    have hsum :
        (∑ a : Fin 2, ∑ b : Fin 2,
          (idTensorFinTwo - outerProd w) (e.symm (a, b)) *
            (idTensorFinTwo - outerProd w) (e.symm (a, b))) =
          2 - 2 * (U0 0 0 * U0 0 0 + U0 1 0 * U0 1 0) +
            (U0 0 0 * U0 0 0 + U0 1 0 * U0 1 0) ^ 2 := by
      simp only [Fin.sum_univ_two, heval, Fin.val_zero, Fin.val_one]
      norm_num; ring
    rw [Fintype.sum_prod_type, hsum, hcol]; norm_num
  have hY1 : multilinearContract (prefixProjMatrix U (1 : Fin 2).val) idTensorFinTwo =
      outerProd w := by
    change multilinearContract (prefixProjMatrix U 1) idTensorFinTwo = outerProd w
    rw [multilinearContract_prefixProjMatrix_succ U (by decide : 0 < 2) idTensorFinTwo,
      prefixProjMatrix_zero, multilinearContract_one]
    exact hmode0
  have hterm1 :
      frobeniusNorm (multilinearContract (prefixProjMatrix U (1 : Fin 2).val) idTensorFinTwo -
        modeEndo 1 (U 1 * (U 1)ᵀ)
          (multilinearContract (prefixProjMatrix U (1 : Fin 2).val) idTensorFinTwo)) ^ 2 = 0 := by
    open scoped Matrix.Norms.Frobenius in
    rw [← frobeniusNorm_modeUnfold_sq 1, modeUnfold_sub, modeUnfold_modeEndo, hY1,
      show modeUnfold (1 : Fin 2) (outerProd w) -
          U 1 * (U 1)ᵀ * modeUnfold (1 : Fin 2) (outerProd w) =
        (1 - U 1 * (U 1)ᵀ) * modeUnfold (1 : Fin 2) (outerProd w) by
        rw [Matrix.sub_mul, Matrix.one_mul]]
    have hbas := isTopLeftSingularBasis_seqHosvdFactor idTensorFinTwo ![1, 1] 1
    rw [show multilinearContract (prefixProjMatrix U (1 : Fin 2).val) idTensorFinTwo =
      outerProd w from hY1] at hbas
    rw [hbas.frobenius_norm_one_sub_mul_transpose_mul_sq]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hle : (modeUnfold (1 : Fin 2) (outerProd w)).rank ≤ j := by
      have hrk : (modeUnfold (1 : Fin 2) (outerProd w)).rank ≤ 1 := by
        rw [modeUnfold_outerProd]; exact Matrix.rank_vecMulVec_le _ _
      exact hrk.trans (Finset.mem_Ico.mp hj).1
    rw [singularValue_eq_zero_of_rank_le hle, zero_pow two_ne_zero]
  rw [hterm0, hterm1, one_pow, add_zero]

end Witnesses

end HOSVD

end Matrix
