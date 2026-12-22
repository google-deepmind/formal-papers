module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Sketched Least Squares and Variational Rayleigh–Ritz Projections

Thin polar factorizations, Frobenius matrix least squares, basis-invariance of variational
Rayleigh–Ritz projections, sketched vector and matrix least-squares bounds, sketched
Rayleigh–Ritz perturbation bounds, and Hermitian symmetrization optimality over `𝕜 ∈ {ℝ, ℂ}`
(`[RCLike 𝕜]`):

1. **Thin polar factorization & orthonormal extensions**: positive definiteness of `Bᴴ * B` and
   `B = U * H` (`U.IsUnitaryCols`, `H.PosDef`) for full-column-rank `B`, single-vector
   orthonormal-column extension, and `[RCLike 𝕜]` mixed spectral–Frobenius inequalities.
2. **Frobenius matrix least squares & Rayleigh–Ritz invariance**: `Matrix.IsMatrixLeastSquaresSol`,
   five-way `List.TFAE` equivalence, Moore–Penrose optimality and full-column-rank uniqueness,
   right-basis invariance under units `R`, and eigenpair/Ritz-vector preservation.
3. **Sketched vector & matrix least-squares bounds**: Bessel-inequality bound
   `‖B c_hat - b‖₂ ≤ (‖S‖₂ / σ_min(S * U)) * ‖B c_opt - b‖₂`, augmented-basis condition-number
   bound, and Frobenius matrix lifts.
4. **Sketched Rayleigh–Ritz perturbation & Hermitian symmetrization**: sharp and `+ 1`
   Rayleigh–Ritz error bounds, Pythagorean Hermitian–skew-Hermitian Frobenius splitting and
   symmetrization optimality, and `[Nontrivial]` `Fin 2` witnesses.

## Main declarations

- `Matrix.posDef_conjTranspose_mul_self_of_mulVec_injective`,
  `Matrix.exists_thin_polar_of_mulVec_injective`, `Matrix.exists_isUnitaryCols_extension`,
  `Matrix.IsUnitaryCols.frobenius_norm_mul_left`, `Matrix.frobenius_norm_mul_le_opNorm_mul`,
  `Matrix.frobenius_norm_mul_le_mul_opNorm`, `Matrix.opNorm_inv_le_inv_minSingularValue`.
- `Matrix.IsMatrixLeastSquaresSol`, `Matrix.isMatrixLeastSquaresSol_iff_forall_col`,
  `Matrix.isMatrixLeastSquaresSol_iff_normal_eq`, `Matrix.isMatrixLeastSquaresSol_tfae`,
  `Matrix.isMatrixLeastSquaresSol_pinv_mul`,
  `Matrix.isMatrixLeastSquaresSol_iff_eq_pinv_mul_of_mulVec_injective`,
  `Matrix.existsUnique_isMatrixLeastSquaresSol_of_mulVec_injective`,
  `Matrix.isMatrixLeastSquaresSol_mul_right_iff`,
  `Matrix.isMatrixLeastSquaresSol_rayleighRitz_mul_right_iff`,
  `Matrix.mulVec_conj_inv_eq_smul_iff`, `Matrix.mul_mulVec_inv_eq`.
- `Matrix.norm_sketchedLeastSquares_sub_le_div_minSingularValue`,
  `Matrix.norm_sketchedLeastSquares_sub_le_of_range_le`,
  `Matrix.frobenius_norm_sketchedMatrixLeastSquares_sub_le_div_minSingularValue`,
  `Matrix.frobenius_norm_sketchedMatrixLeastSquares_sub_le_of_range_le`,
  `Matrix.frobenius_norm_rayleighRitz_sub_sketched_le_sharp`,
  `Matrix.frobenius_norm_rayleighRitz_sub_sketched_le`,
  `Matrix.IsHermitian.frobenius_norm_sq_sub_eq_symm_add_skew`,
  `Matrix.IsHermitian.frobenius_norm_sub_symmPart_le`.
- `Matrix.exists_isMatrixLeastSquaresSol_fin_two`,
  `Matrix.exists_not_isMatrixLeastSquaresSol_fin_two`,
  `Matrix.sketchedLeastSquares_bound_sharp_fin_two`,
  `Matrix.exists_hermitian_symmPart_strict_lt_fin_two`.

## References

* Rajarshi Saha, Varun Srivastava, Mert Pilanci, *Matrix Compression via Randomized Low Rank and
  Low Precision Factorization*, arXiv:2310.11028 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Thin polar factorization, orthonormal extensions, and mixed spectral–Frobenius norms -/

section ThinPolarAndExtensions

private lemma toEuclideanLin_mul_apply {𝕜 n r p : Type*} [RCLike 𝕜] [Fintype r] [Fintype p]
    [DecidableEq r] [DecidableEq p] (A : Matrix n r 𝕜) (B : Matrix r p 𝕜)
    (x : EuclideanSpace 𝕜 p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

private lemma isUnit_conjTranspose_of_isUnit {𝕜 r : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    {H : Matrix r r 𝕜} (hH : IsUnit H) : IsUnit Hᴴ := by
  rw [isUnit_iff_isUnit_det] at hH ⊢; rw [det_conjTranspose]; exact hH.map (starRingEnd 𝕜)

variable {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n] [Fintype r]

/-- For a full-column-rank matrix `B : Matrix n r 𝕜` (`Function.Injective B.mulVec`), the Gram
matrix `Bᴴ * B` is Hermitian positive definite. -/
theorem posDef_conjTranspose_mul_self_of_mulVec_injective {B : Matrix n r 𝕜}
    (hB : Function.Injective B.mulVec) : (Bᴴ * B).PosDef :=
  PosDef.conjTranspose_mul_self B hB

/-- **Thin polar factorization for full-column-rank matrices**: every `B : Matrix n r 𝕜` with
`Function.Injective B.mulVec` factors as `B = U * H` where `U.IsUnitaryCols` (`Uᴴ * U = 1`) and
`H : Matrix r r 𝕜` is positive definite (in particular `IsUnit H`), constructed via
`H = CFC.sqrt (Bᴴ * B)` and `U = B * H⁻¹`. -/
theorem exists_thin_polar_of_mulVec_injective [DecidableEq r] {B : Matrix n r 𝕜}
    (hB : Function.Injective B.mulVec) :
    ∃ (U : Matrix n r 𝕜) (H : Matrix r r 𝕜),
      U.IsUnitaryCols ∧ H.PosDef ∧ IsUnit H ∧ B = U * H := by
  let G : Matrix r r 𝕜 := Bᴴ * B
  have hG : G.PosDef := PosDef.conjTranspose_mul_self B hB
  let H : Matrix r r 𝕜 := CFC.sqrt G
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hH_unit : IsUnit H := hG.isStrictlyPositive.isUnit_cfcSqrt G
  have hH_det : IsUnit H.det := (isUnit_iff_isUnit_det H).mp hH_unit
  let U : Matrix n r 𝕜 := B * H⁻¹
  have hU_cols : U.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    calc Uᴴ * U = (H⁻¹)ᴴ * (Bᴴ * B) * H⁻¹ := by simp [U, conjTranspose_mul, Matrix.mul_assoc]
      _ = (H⁻¹ * H) * (H * H⁻¹) := by
          rw [conjTranspose_nonsing_inv, hH_psd.isHermitian.eq,
            show Bᴴ * B = H * H from (CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg).symm]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul H hH_det, mul_nonsing_inv H hH_det, Matrix.one_mul]
  exact ⟨U, H, hU_cols, hH_psd.posDef_iff_det_ne_zero.mpr hH_det.ne_zero, hH_unit, by
    simp only [U, Matrix.mul_assoc, nonsing_inv_mul H hH_det, Matrix.mul_one]⟩

/-- **Orthonormal-column extension by a single vector**: given `U : Matrix n r 𝕜` with
`U.IsUnitaryCols` and `b : EuclideanSpace 𝕜 n`, either `b` already lies in the column space
`LinearMap.range U.toEuclideanLin`, or appending the normalized orthogonal residual yields a
unitary-column matrix `Utilde : Matrix n (r ⊕ Unit) 𝕜` whose column space contains both
`LinearMap.range U.toEuclideanLin` and `b`. -/
theorem exists_isUnitaryCols_extension [DecidableEq r] {U : Matrix n r 𝕜}
    (hU : U.IsUnitaryCols) (b : EuclideanSpace 𝕜 n) :
    b ∈ LinearMap.range U.toEuclideanLin ∨
      ∃ Utilde : Matrix n (r ⊕ Unit) 𝕜,
        Utilde.IsUnitaryCols ∧
          LinearMap.range U.toEuclideanLin ≤ LinearMap.range Utilde.toEuclideanLin ∧
          b ∈ LinearMap.range Utilde.toEuclideanLin := by
  classical
  let coeff : EuclideanSpace 𝕜 r := Uᴴ.toEuclideanLin b
  let res : EuclideanSpace 𝕜 n := b - U.toEuclideanLin coeff
  by_cases hres : res = 0
  · exact Or.inl ⟨coeff, (sub_eq_zero.mp hres).symm⟩
  · right
    have hres_pos : 0 < ‖res‖ := norm_pos_iff.mpr hres
    let u : EuclideanSpace 𝕜 n := ((‖res‖⁻¹ : ℝ) : 𝕜) • res
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hres_pos),
        inv_mul_cancel₀ hres_pos.ne']
    have hUu : Uᴴ.toEuclideanLin u = 0 := by
      have hUres : Uᴴ.toEuclideanLin res = 0 := by
        rw [map_sub, ← toEuclideanLin_mul_apply, isUnitaryCols_iff.mp hU]
        simp [coeff, toEuclideanLin, toLpLin_one]
      simp [u, hUres]
    let Utilde : Matrix n (r ⊕ Unit) 𝕜 := Matrix.of fun i j ↦ Sum.elim (U i) (fun _ ↦ u.ofLp i) j
    have hUtilde : Utilde.IsUnitaryCols := by
      rw [isUnitaryCols_iff]; ext a c
      rcases a with j₁ | _ <;> rcases c with j₂ | _
      · simpa [Utilde, Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (isUnitaryCols_iff.mp hU) j₁) j₂
      · simpa [Utilde, Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct, Matrix.one_apply] using
          show (Uᴴ.toEuclideanLin u).ofLp j₁ = 0 by simp [hUu]
      · have hconj :=
          congrArg (starRingEnd 𝕜) (show (Uᴴ.toEuclideanLin u).ofLp j₂ = 0 by simp [hUu])
        simp only [map_zero, toLpLin_apply, mulVec, dotProduct, conjTranspose_apply,
          WithLp.ofLp_toLp, map_sum, map_mul, ← RCLike.star_def, star_star] at hconj
        simpa [Utilde, Matrix.mul_apply, Matrix.one_apply, mul_comm] using hconj
      · have hsq : star u.ofLp ⬝ᵥ u.ofLp = 1 := by
          rw [show star u.ofLp ⬝ᵥ u.ofLp = ((‖u‖ ^ 2 : ℝ) : 𝕜) by
            rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, RCLike.conj_mul],
            hu_norm, one_pow, RCLike.ofReal_one]
        simpa [Utilde, Matrix.mul_apply, dotProduct, Matrix.one_apply] using hsq
    refine ⟨Utilde, hUtilde, fun _ ⟨v, hv⟩ ↦ ⟨WithLp.toLp 2 (Sum.elim v.ofLp fun _ ↦ 0),
      hv ▸ WithLp.ofLp_injective 2 (by ext i; simp [Utilde, toLpLin_apply, mulVec, dotProduct])⟩,
      ⟨WithLp.toLp 2 (Sum.elim coeff.ofLp fun _ ↦ ((‖res‖ : ℝ) : 𝕜)), WithLp.ofLp_injective 2 <| by
        ext i
        have hres_eq : U.toEuclideanLin coeff + ((‖res‖ : ℝ) : 𝕜) • u = b := by
          rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hres_pos.ne', RCLike.ofReal_one,
            one_smul]; simp [res]
        simpa [Utilde, toLpLin_apply, mulVec, dotProduct, RCLike.real_smul_eq_coe_mul, mul_comm]
          using congrFun (congrArg WithLp.ofLp hres_eq) i⟩⟩

end ThinPolarAndExtensions

section MixedNormBounds

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p]

open scoped Matrix.Norms.Frobenius in
/-- **Left unitary-column invariance of the Frobenius norm** over `𝕜 ∈ {ℝ, ℂ}`: if
`Q.IsUnitaryCols` (`Qᴴ * Q = 1`), then `‖Q * M‖_F = ‖M‖_F`. -/
theorem IsUnitaryCols.frobenius_norm_mul_left [DecidableEq n] {Q : Matrix m n 𝕜}
    (hQ : Q.IsUnitaryCols) (M : Matrix n p 𝕜) : ‖Q * M‖ = ‖M‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_sum_norm_col_sq, frobenius_norm_sq_eq_sum_norm_col_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show WithLp.toLp 2 ((Q * M).col j) = Q.toEuclideanLin (WithLp.toLp 2 (M.col j)) from
      WithLp.ofLp_injective 2 col_mul_eq_mulVec_col, hQ.norm_toEuclideanLin]

open scoped Matrix.Norms.Frobenius in
/-- **Left mixed spectral–Frobenius submultiplicativity** over `𝕜 ∈ {ℝ, ℂ}`:
`‖A * B‖_F ≤ ‖A‖_{2 → 2} * ‖B‖_F`. -/
theorem frobenius_norm_mul_le_opNorm_mul [DecidableEq n] (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) :
    ‖A * B‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B‖ :=
  (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp <| by
    rw [mul_pow, frobenius_norm_sq_eq_sum_norm_col_sq, frobenius_norm_sq_eq_sum_norm_col_sq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show WithLp.toLp 2 ((A * B).col j) =
        A.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (B.col j)) from
      WithLp.ofLp_injective 2 col_mul_eq_mulVec_col, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.toEuclideanLin.toContinuousLinearMap.le_opNorm _) 2

open scoped Matrix.Norms.Frobenius in
/-- **Right mixed Frobenius–spectral submultiplicativity** over `𝕜 ∈ {ℝ, ℂ}`:
`‖A * B‖_F ≤ ‖A‖_F * ‖B‖_{2 → 2}`. -/
theorem frobenius_norm_mul_le_mul_opNorm [DecidableEq p] (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) :
    ‖A * B‖ ≤ ‖A‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  have hconj : ‖Bᴴ.toEuclideanLin.toContinuousLinearMap‖ =
      ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
    open scoped Matrix.Norms.L2Operator in exact l2_opNorm_conjTranspose B
  calc ‖A * B‖ = ‖Bᴴ * Aᴴ‖ := by rw [← frobenius_norm_conjTranspose, conjTranspose_mul]
    _ ≤ ‖Bᴴ.toEuclideanLin.toContinuousLinearMap‖ * ‖Aᴴ‖ :=
      frobenius_norm_mul_le_opNorm_mul Bᴴ Aᴴ
    _ = ‖A‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
      rw [hconj, frobenius_norm_conjTranspose, mul_comm]

/-- For nonsingular `R : Matrix n n 𝕜` with `0 < R.minSingularValue`, the Euclidean operator norm
of `R⁻¹` is bounded above by `R.minSingularValue⁻¹`. -/
theorem opNorm_inv_le_inv_minSingularValue [DecidableEq n] {R : Matrix n n 𝕜} (hR : IsUnit R)
    (hσ : 0 < R.minSingularValue) :
    ‖R⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ R.minSingularValue⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ.le) fun y ↦ ?_
  have hcoerc := R.minSingularValue_mul_norm_le (R⁻¹.toEuclideanLin y)
  rw [← toEuclideanLin_mul_apply, mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR)] at hcoerc
  simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply] at hcoerc
  change ‖R⁻¹.toEuclideanLin y‖ ≤ R.minSingularValue⁻¹ * ‖y‖
  rw [inv_mul_eq_div, le_div_iff₀' hσ]; exact hcoerc

end MixedNormBounds

/-! ### 2. Frobenius matrix least squares and Rayleigh–Ritz basis invariance -/

section MatrixLeastSquaresDefs

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype k]

/-- A matrix `M : Matrix n k 𝕜` is a *Frobenius matrix least-squares minimizer* for `(A, B)` if
`‖A * M - B‖_F ≤ ‖A * N - B‖_F` for every `N : Matrix n k 𝕜`. -/
def IsMatrixLeastSquaresSol (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) (M : Matrix n k 𝕜) : Prop :=
  ∀ N : Matrix n k 𝕜, ‖A * M - B‖ ≤ ‖A * N - B‖

/-- Definitional unfolding of `Matrix.IsMatrixLeastSquaresSol`. -/
theorem isMatrixLeastSquaresSol_def (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) (M : Matrix n k 𝕜) :
    A.IsMatrixLeastSquaresSol B M ↔ ∀ N : Matrix n k 𝕜, ‖A * M - B‖ ≤ ‖A * N - B‖ := Iff.rfl

/-- Simplification characterization of `Matrix.IsMatrixLeastSquaresSol`. -/
@[simp, grind =]
theorem isMatrixLeastSquaresSol_iff {A : Matrix m n 𝕜} {B : Matrix m k 𝕜} {M : Matrix n k 𝕜} :
    A.IsMatrixLeastSquaresSol B M ↔ ∀ N : Matrix n k 𝕜, ‖A * M - B‖ ≤ ‖A * N - B‖ := Iff.rfl

/-- Any exact matrix solution `A * M = B` is a Frobenius matrix least-squares minimizer. -/
theorem isMatrixLeastSquaresSol_of_mul_eq {A : Matrix m n 𝕜} {B : Matrix m k 𝕜} {M : Matrix n k 𝕜}
    (h : A * M = B) : A.IsMatrixLeastSquaresSol B M := fun _ ↦ by
  rw [h, sub_self, norm_zero]; exact norm_nonneg _

/-- Every matrix is a Frobenius matrix least-squares minimizer for the zero coefficient matrix. -/
theorem isMatrixLeastSquaresSol_zero_left (B : Matrix m k 𝕜) (M : Matrix n k 𝕜) :
    (0 : Matrix m n 𝕜).IsMatrixLeastSquaresSol B M := by simp

/-- The zero matrix is a Frobenius matrix least-squares minimizer for a zero right-hand side. -/
theorem isMatrixLeastSquaresSol_zero_zero (A : Matrix m n 𝕜) :
    A.IsMatrixLeastSquaresSol (0 : Matrix m k 𝕜) 0 :=
  isMatrixLeastSquaresSol_of_mul_eq (Matrix.mul_zero A)

end MatrixLeastSquaresDefs

section MatrixLeastSquaresEquivalences

open scoped Matrix.Norms.Frobenius

private lemma toEuclideanLin_col_sub {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) (M : Matrix n k 𝕜) (j : k) :
    WithLp.toLp 2 ((A * M - B).col j) =
      A.toEuclideanLin (WithLp.toLp 2 (M.col j)) - WithLp.toLp 2 (B.col j) := by
  apply WithLp.ofLp_injective 2; ext i
  simpa [toLpLin_apply, Matrix.col_apply] using
    congrArg (· - B i j) (congrFun (col_mul_eq_mulVec_col (M := A) (N := M) (i := j)) i)

variable {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype k]

/-- **Columnwise characterization of Frobenius matrix least squares**: `M` minimizes `‖A * M - B‖_F`
if and only if every column `M.col j` is a Euclidean vector least-squares minimizer for
`(A, B.col j)`. -/
theorem isMatrixLeastSquaresSol_iff_forall_col [DecidableEq n] {A : Matrix m n 𝕜}
    {B : Matrix m k 𝕜} {M : Matrix n k 𝕜} :
    A.IsMatrixLeastSquaresSol B M ↔
      ∀ j : k, A.IsLeastSquaresSol (WithLp.toLp 2 (B.col j)) (WithLp.toLp 2 (M.col j)) := by
  classical
  constructor
  · intro hM j y
    let N : Matrix n k 𝕜 := Matrix.of fun i j' ↦ if j' = j then y.ofLp i else M i j'
    have hle : ‖A * M - B‖ ^ 2 ≤ ‖A * N - B‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM N) 2
    rw [frobenius_norm_sq_eq_sum_norm_col_sq, frobenius_norm_sq_eq_sum_norm_col_sq] at hle
    have hN_col (j' : k) :
        WithLp.toLp 2 (N.col j') = if j' = j then y else WithLp.toLp 2 (M.col j') := by
      split_ifs with hj <;> exact WithLp.ofLp_injective 2 (by ext i; simp [N, hj, Matrix.col_apply])
    have herase :
        ∑ j' ∈ Finset.univ.erase j, ‖WithLp.toLp 2 ((A * N - B).col j')‖ ^ 2 =
          ∑ j' ∈ Finset.univ.erase j, ‖WithLp.toLp 2 ((A * M - B).col j')‖ ^ 2 :=
      Finset.sum_congr rfl fun j' hj' ↦ by
        rw [toEuclideanLin_col_sub, toEuclideanLin_col_sub, hN_col j',
          ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hj' h)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun j' ↦ ‖WithLp.toLp 2 ((A * N - B).col j')‖ ^ 2)
        (Finset.mem_univ j), herase] at hle
    have hsq : ‖WithLp.toLp 2 ((A * M - B).col j)‖ ^ 2 ≤
        ‖WithLp.toLp 2 ((A * N - B).col j)‖ ^ 2 := by linarith
    rw [toEuclideanLin_col_sub, toEuclideanLin_col_sub, hN_col j,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · intro hcol N
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_norm_col_sq, frobenius_norm_sq_eq_sum_norm_col_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [toEuclideanLin_col_sub, toEuclideanLin_col_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcol j (WithLp.toLp 2 (N.col j))) 2

/-- **Matrix normal equations (`Aᴴ * A * M = Aᴴ * B`)**: `M` is a Frobenius matrix least-squares
minimizer for `(A, B)` if and only if `Aᴴ * A * M = Aᴴ * B`. -/
theorem isMatrixLeastSquaresSol_iff_conjTranspose_mul_eq {A : Matrix m n 𝕜} {B : Matrix m k 𝕜}
    {M : Matrix n k 𝕜} :
    A.IsMatrixLeastSquaresSol B M ↔ Aᴴ * A * M = Aᴴ * B := by
  classical
  rw [isMatrixLeastSquaresSol_iff_forall_col]
  refine ⟨fun h ↦ ?_, fun h j ↦ isLeastSquaresSol_iff_normal_mulVec.mpr <| by
      ext i; simpa [← col_mul_eq_mulVec_col] using congrFun (congrFun h i) j⟩
  ext i j
  simpa [← col_mul_eq_mulVec_col] using
    congrFun (isLeastSquaresSol_iff_normal_mulVec.mp (h j)) i

/-- **Matrix normal equations (`Aᴴ * (A * M - B) = 0`)**: `M` is a Frobenius matrix least-squares
minimizer for `(A, B)` if and only if `Aᴴ * (A * M - B) = 0`. -/
theorem isMatrixLeastSquaresSol_iff_normal_eq {A : Matrix m n 𝕜} {B : Matrix m k 𝕜}
    {M : Matrix n k 𝕜} :
    A.IsMatrixLeastSquaresSol B M ↔ Aᴴ * (A * M - B) = 0 := by
  rw [isMatrixLeastSquaresSol_iff_conjTranspose_mul_eq, Matrix.mul_sub, Matrix.mul_assoc,
    sub_eq_zero]

/-- **Moore–Penrose range-projection characterization of matrix least squares**:
`A.IsMatrixLeastSquaresSol B M` holds if and only if `A * M = A * A.pinv * B`. -/
theorem isMatrixLeastSquaresSol_iff_mul_pinv_mul {A : Matrix m n 𝕜} {B : Matrix m k 𝕜}
    {M : Matrix n k 𝕜} :
    A.IsMatrixLeastSquaresSol B M ↔ A * M = A * A.pinv * B := by
  classical
  rw [isMatrixLeastSquaresSol_iff_forall_col]
  simp_rw [isLeastSquaresSol_iff_toEuclideanLin_eq]
  refine ⟨fun h ↦ ?_, fun h j ↦ WithLp.ofLp_injective 2 <| by
      ext i; simpa [toLpLin_apply, ← col_mul_eq_mulVec_col, Matrix.col_apply, Matrix.mul_assoc]
        using congrFun (congrFun h i) j⟩
  ext i j
  simpa [toLpLin_apply, ← col_mul_eq_mulVec_col, Matrix.col_apply, Matrix.mul_assoc] using
    congrFun (congrArg WithLp.ofLp (h j)) i

/-- **Five-way equivalence (`List.TFAE`) for Frobenius matrix least squares**: Frobenius
minimization, columnwise Euclidean minimization, normal equations `Aᴴ * (A * M - B) = 0`,
`Aᴴ * A * M = Aᴴ * B`, and range projection `A * M = A * A.pinv * B`. -/
theorem isMatrixLeastSquaresSol_tfae [DecidableEq n] (A : Matrix m n 𝕜)
    (B : Matrix m k 𝕜) (M : Matrix n k 𝕜) :
    List.TFAE
      [A.IsMatrixLeastSquaresSol B M,
        ∀ j : k, A.IsLeastSquaresSol (WithLp.toLp 2 (B.col j)) (WithLp.toLp 2 (M.col j)),
        Aᴴ * (A * M - B) = 0,
        Aᴴ * A * M = Aᴴ * B,
        A * M = A * A.pinv * B] := by
  tfae_have 1 ↔ 2 := isMatrixLeastSquaresSol_iff_forall_col
  tfae_have 1 ↔ 3 := isMatrixLeastSquaresSol_iff_normal_eq
  tfae_have 1 ↔ 4 := isMatrixLeastSquaresSol_iff_conjTranspose_mul_eq
  tfae_have 1 ↔ 5 := isMatrixLeastSquaresSol_iff_mul_pinv_mul
  tfae_finish

/-- The Moore–Penrose product `A.pinv * B` is always a Frobenius matrix least-squares minimizer
for `(A, B)`. -/
theorem isMatrixLeastSquaresSol_pinv_mul (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) :
    A.IsMatrixLeastSquaresSol B (A.pinv * B) := by
  rw [isMatrixLeastSquaresSol_iff_mul_pinv_mul, Matrix.mul_assoc]

/-- For a full-column-rank matrix `A` (`Function.Injective A.mulVec`), `M` is a Frobenius matrix
least-squares minimizer for `(A, B)` if and only if `M = A.pinv * B`. -/
theorem isMatrixLeastSquaresSol_iff_eq_pinv_mul_of_mulVec_injective {A : Matrix m n 𝕜}
    (hA : Function.Injective A.mulVec) {B : Matrix m k 𝕜} {M : Matrix n k 𝕜} :
    A.IsMatrixLeastSquaresSol B M ↔ M = A.pinv * B := by
  refine ⟨fun hM ↦ ?_, fun hM ↦ hM ▸ isMatrixLeastSquaresSol_pinv_mul A B⟩
  have hmul : A * M = A * (A.pinv * B) := by
    rw [← Matrix.mul_assoc]; exact isMatrixLeastSquaresSol_iff_mul_pinv_mul.mp hM
  ext i j
  have hcol : A *ᵥ M.col j = A *ᵥ (A.pinv * B).col j := by
    rw [← col_mul_eq_mulVec_col, ← col_mul_eq_mulVec_col, hmul]
  exact congrFun (hA hcol) i

/-- A full-column-rank matrix `A` admits a unique Frobenius matrix least-squares minimizer for
every right-hand side `B`. -/
theorem existsUnique_isMatrixLeastSquaresSol_of_mulVec_injective {A : Matrix m n 𝕜}
    (hA : Function.Injective A.mulVec) (B : Matrix m k 𝕜) :
    ∃! M : Matrix n k 𝕜, A.IsMatrixLeastSquaresSol B M :=
  ⟨A.pinv * B, isMatrixLeastSquaresSol_pinv_mul A B,
    fun _ hM ↦ (isMatrixLeastSquaresSol_iff_eq_pinv_mul_of_mulVec_injective hA).mp hM⟩

/-- For a unitary-column matrix `Q` (`Q.IsUnitaryCols`), `M` is a Frobenius matrix least-squares
minimizer for `(Q, B)` if and only if `M = Qᴴ * B`. -/
theorem IsUnitaryCols.isMatrixLeastSquaresSol_iff [DecidableEq n] {Q : Matrix m n 𝕜}
    (hQ : Q.IsUnitaryCols) {B : Matrix m k 𝕜} {M : Matrix n k 𝕜} :
    Q.IsMatrixLeastSquaresSol B M ↔ M = Qᴴ * B := by
  rw [isMatrixLeastSquaresSol_iff_conjTranspose_mul_eq, isUnitaryCols_iff.mp hQ, Matrix.one_mul]

/-- **Right-basis invariance of matrix least squares**: for every invertible change of basis
`R : Matrix n n 𝕜` (`IsUnit R`), `M` solves `min ‖B * M - Y‖_F` if and only if `R⁻¹ * M * R`
solves `min ‖(B * R) * M' - Y * R‖_F`. -/
theorem isMatrixLeastSquaresSol_mul_right_iff [DecidableEq n] {B Y : Matrix m n 𝕜}
    {M R : Matrix n n 𝕜} (hR : IsUnit R) :
    B.IsMatrixLeastSquaresSol Y M ↔
      (B * R).IsMatrixLeastSquaresSol (Y * R) (R⁻¹ * M * R) := by
  have hdetR : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hdetRH : IsUnit Rᴴ.det := (isUnit_iff_isUnit_det Rᴴ).mp (isUnit_conjTranspose_of_isUnit hR)
  rw [isMatrixLeastSquaresSol_iff_normal_eq, isMatrixLeastSquaresSol_iff_normal_eq]
  have hexpr :
      (B * R)ᴴ * ((B * R) * (R⁻¹ * M * R) - Y * R) = Rᴴ * (Bᴴ * (B * M - Y)) * R := by
    have hmul : (B * R) * (R⁻¹ * M * R) = B * M * R := by
      calc (B * R) * (R⁻¹ * M * R) = B * (R * R⁻¹) * M * R := by simp only [Matrix.mul_assoc]
        _ = B * M * R := by rw [mul_nonsing_inv R hdetR, Matrix.mul_one]
    rw [hmul, conjTranspose_mul, ← Matrix.sub_mul, Matrix.mul_assoc Rᴴ, ← Matrix.mul_assoc Bᴴ]
    simp only [Matrix.mul_assoc]
  rw [hexpr]
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  calc
    Bᴴ * (B * M - Y) = (Rᴴ)⁻¹ * (Rᴴ * (Bᴴ * (B * M - Y)) * R) * R⁻¹ := by
        simp only [Matrix.mul_assoc, mul_nonsing_inv R hdetR, Matrix.mul_one]
        rw [← Matrix.mul_assoc (Rᴴ)⁻¹, nonsing_inv_mul Rᴴ hdetRH, Matrix.one_mul]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- **Basis invariance of variational Rayleigh–Ritz projections**: if `Xbar = X * R` with
`IsUnit R`, then `M` minimizes `‖X * M - A * X‖_F` if and only if `R⁻¹ * M * R` minimizes
`‖Xbar * M' - A * Xbar‖_F`. -/
theorem isMatrixLeastSquaresSol_rayleighRitz_mul_right_iff [DecidableEq n] (A : Matrix m m 𝕜)
    (X : Matrix m n 𝕜) {M R : Matrix n n 𝕜} (hR : IsUnit R) :
    X.IsMatrixLeastSquaresSol (A * X) M ↔
      (X * R).IsMatrixLeastSquaresSol (A * (X * R)) (R⁻¹ * M * R) := by
  simpa only [Matrix.mul_assoc] using isMatrixLeastSquaresSol_mul_right_iff (B := X) (Y := A * X) hR

end MatrixLeastSquaresEquivalences

section EigenpairInvariance

variable {R_ring m r : Type*} [CommRing R_ring] [Fintype r] [DecidableEq r]

/-- **Eigenpair preservation under basis change**: for `IsUnit R`, `(μ, y)` is an eigenpair of
`M` if and only if `(μ, R⁻¹ *ᵥ y)` is an eigenpair of `R⁻¹ * M * R`. -/
theorem mulVec_conj_inv_eq_smul_iff {M R : Matrix r r R_ring} (hR : IsUnit R)
    (y : r → R_ring) (μ : R_ring) :
    M *ᵥ y = μ • y ↔ (R⁻¹ * M * R) *ᵥ (R⁻¹ *ᵥ y) = μ • (R⁻¹ *ᵥ y) := by
  have hdetR : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hsimp : (R⁻¹ * M * R) *ᵥ (R⁻¹ *ᵥ y) = R⁻¹ *ᵥ (M *ᵥ y) := by
    rw [mulVec_mulVec, Matrix.mul_assoc (R⁻¹ * M), mul_nonsing_inv R hdetR, Matrix.mul_one,
      ← mulVec_mulVec]
  rw [hsimp, ← mulVec_smul]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  calc M *ᵥ y = R *ᵥ (R⁻¹ *ᵥ (M *ᵥ y)) := by
        rw [mulVec_mulVec, mul_nonsing_inv R hdetR, one_mulVec]
    _ = R *ᵥ (R⁻¹ *ᵥ (μ • y)) := by rw [h]
    _ = μ • y := by rw [mulVec_mulVec, mul_nonsing_inv R hdetR, one_mulVec]

/-- **Ritz-vector invariance under basis change**: for `IsUnit R`,
`(X * R) *ᵥ (R⁻¹ *ᵥ y) = X *ᵥ y`. -/
theorem mul_mulVec_inv_eq (X : Matrix m r R_ring) {R : Matrix r r R_ring} (hR : IsUnit R)
    (y : r → R_ring) : (X * R) *ᵥ (R⁻¹ *ᵥ y) = X *ᵥ y := by
  rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR),
    Matrix.mul_one]

end EigenpairInvariance

/-! ### 3. Sketched vector least-squares residual bounds -/

section SketchedVectorLeastSquares

open scoped Matrix.Norms.L2Operator

variable {𝕜 n r s : Type*} [RCLike 𝕜] [Fintype n] [Fintype r] [Fintype s]

private lemma bessel_two_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_𝕜 = 0) (z : E) :
    ‖⟪e₁, z⟫_𝕜‖ ^ 2 + ‖⟪e₂, z⟫_𝕜‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  let α : 𝕜 := ⟪e₁, z⟫_𝕜; let β : 𝕜 := ⟪e₂, z⟫_𝕜; let p : E := α • e₁ + β • e₂
  have hp_norm_sq : ‖p‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := 𝕜), inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero,
      map_zero, mul_zero, add_zero, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one]
  have hp_orth : ⟪p, z - p⟫_𝕜 = 0 := by
    have h1 : ⟪e₁, p⟫_𝕜 = α := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, horth, mul_zero, add_zero,
        inner_self_eq_norm_sq_to_K, he₁, RCLike.ofReal_one, one_pow, mul_one]
    have h2 : ⟪e₂, p⟫_𝕜 = β := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, ← inner_conj_symm, horth, map_zero,
        mul_zero, zero_add, inner_self_eq_norm_sq_to_K, he₂, RCLike.ofReal_one, one_pow, mul_one]
    rw [inner_sub_right, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, h1, h2]
    change (starRingEnd 𝕜) α * α + (starRingEnd 𝕜) β * β -
      ((starRingEnd 𝕜) α * α + (starRingEnd 𝕜) β * β) = 0; ring
  have hpyth : ‖z‖ ^ 2 = ‖p‖ ^ 2 + ‖z - p‖ ^ 2 := by
    conv_lhs => rw [← add_sub_cancel p z]
    rw [norm_add_sq (𝕜 := 𝕜), hp_orth, map_zero, mul_zero, add_zero]
  linarith [sq_nonneg ‖z - p‖]

private lemma l2_opNorm_mul_isUnitaryCols_le [DecidableEq n] [DecidableEq r] (S : Matrix s n 𝕜)
    {U : Matrix n r 𝕜} (hU : U.IsUnitaryCols) : ‖S * U‖ ≤ ‖S‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun x ↦ ?_
  change ‖(S * U).toEuclideanLin x‖ ≤ ‖S‖ * ‖x‖
  rw [toEuclideanLin_mul_apply]
  exact (S.l2_opNorm_mulVec (U.toEuclideanLin x)).trans_eq (by rw [hU.norm_toEuclideanLin])

private lemma cancel_conjTranspose_unit_toEuclideanLin [DecidableEq r] {H : Matrix r r 𝕜}
    (hH : IsUnit H) {v : EuclideanSpace 𝕜 r} (hv : Hᴴ.toEuclideanLin v = 0) : v = 0 := by
  have hdetHH : IsUnit Hᴴ.det :=
    (isUnit_iff_isUnit_det Hᴴ).mp (isUnit_conjTranspose_of_isUnit hH)
  have hmul := congrArg (Hᴴ)⁻¹.toEuclideanLin hv
  rw [← toEuclideanLin_mul_apply, nonsing_inv_mul Hᴴ hdetHH, map_zero] at hmul
  simpa [toEuclideanLin, toLpLin_one] using hmul

/-- **Sketched vector least-squares residual bound (Bessel inequality form)**: let `B = U * H`
with `U.IsUnitaryCols` and `IsUnit H`, let `S : Matrix s n 𝕜` satisfy
`0 < (S * U).minSingularValue`, and let `c_opt` and `c_hat` minimize `‖B c - b‖₂` and
`‖S (B c - b)‖₂` respectively. Then
`‖B c_hat - b‖₂ ≤ (‖S‖₂ / (S * U).minSingularValue) * ‖B c_opt - b‖₂`. -/
theorem norm_sketchedLeastSquares_sub_le_div_minSingularValue [DecidableEq n] [DecidableEq r]
    {B U : Matrix n r 𝕜} {H : Matrix r r 𝕜} (hU : U.IsUnitaryCols) (hH : IsUnit H)
    (hBUH : B = U * H) (S : Matrix s n 𝕜) (b : EuclideanSpace 𝕜 n)
    (hσ : 0 < (S * U).minSingularValue) {c_opt c_hat : EuclideanSpace 𝕜 r}
    (hc_opt : B.IsLeastSquaresSol b c_opt)
    (hc_hat : (S * B).IsLeastSquaresSol (S.toEuclideanLin b) c_hat) :
    ‖B.toEuclideanLin c_hat - b‖ ≤
      (‖S‖ / (S * U).minSingularValue) * ‖B.toEuclideanLin c_opt - b‖ := by
  classical
  let res : EuclideanSpace 𝕜 n := b - U.toEuclideanLin (Uᴴ.toEuclideanLin b)
  let w : EuclideanSpace 𝕜 r := Uᴴ.toEuclideanLin (B.toEuclideanLin c_hat - b)
  have hUres : Uᴴ.toEuclideanLin res = 0 := by
    rw [map_sub, ← toEuclideanLin_mul_apply, isUnitaryCols_iff.mp hU]
    simp [toEuclideanLin, toLpLin_one]
  have hdecomp (c : EuclideanSpace 𝕜 r) :
      B.toEuclideanLin c - b =
        U.toEuclideanLin (Uᴴ.toEuclideanLin (B.toEuclideanLin c - b)) - res := by
    have hUH : Uᴴ.toEuclideanLin (B.toEuclideanLin c) = H.toEuclideanLin c := by
      rw [hBUH, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, isUnitaryCols_iff.mp hU,
        Matrix.one_mul]
    rw [map_sub, hUH, map_sub, ← toEuclideanLin_mul_apply, ← hBUH]; simp only [res]; abel
  have hchat_eq : B.toEuclideanLin c_hat - b = U.toEuclideanLin w - res := hdecomp c_hat
  have horth_res (v : EuclideanSpace 𝕜 r) : ⟪U.toEuclideanLin v, res⟫_𝕜 = 0 := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hUres,
      inner_zero_right]
  have hchat_pyth : ‖B.toEuclideanLin c_hat - b‖ ^ 2 = ‖w‖ ^ 2 + ‖res‖ ^ 2 := by
    rw [hchat_eq, sub_eq_add_neg, norm_add_sq (𝕜 := 𝕜), inner_neg_right, horth_res w, neg_zero,
      map_zero, mul_zero, add_zero, norm_neg, hU.norm_toEuclideanLin]
  have hopt_norm : ‖B.toEuclideanLin c_opt - b‖ = ‖res‖ := by
    have hUopt : Uᴴ.toEuclideanLin (B.toEuclideanLin c_opt - b) = 0 :=
      cancel_conjTranspose_unit_toEuclideanLin hH <| by
        rw [← toEuclideanLin_mul_apply, ← conjTranspose_mul, ← hBUH, map_sub,
          ← toEuclideanLin_mul_apply, isLeastSquaresSol_iff_normal_eq.mp hc_opt, sub_self]
    rw [hdecomp c_opt, hUopt, map_zero, zero_sub, norm_neg]
  have hSU_norm : (S * U)ᴴ.toEuclideanLin (S.toEuclideanLin (U.toEuclideanLin w - res)) = 0 :=
    cancel_conjTranspose_unit_toEuclideanLin hH <| by
      rw [← toEuclideanLin_mul_apply, ← conjTranspose_mul, Matrix.mul_assoc, ← hBUH, ← hchat_eq,
        map_sub, ← toEuclideanLin_mul_apply, map_sub, ← toEuclideanLin_mul_apply,
        isLeastSquaresSol_iff_normal_eq.mp hc_hat, sub_self]
  let u : EuclideanSpace 𝕜 s := (S * U).toEuclideanLin w
  let z : EuclideanSpace 𝕜 n := Sᴴ.toEuclideanLin u
  have hu_eq : u = S.toEuclideanLin (U.toEuclideanLin w) := toEuclideanLin_mul_apply S U w
  have hSU_eq : (S * U)ᴴ.toEuclideanLin u = (S * U)ᴴ.toEuclideanLin (S.toEuclideanLin res) := by
    rw [map_sub, map_sub, sub_eq_zero] at hSU_norm; simpa [hu_eq] using hSU_norm
  have hinner_w : ⟪U.toEuclideanLin w, z⟫_𝕜 = ((‖u‖ ^ 2 : ℝ) : 𝕜) := by
    dsimp only [z]
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, ← hu_eq,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  have hinner_res : ⟪res, z⟫_𝕜 = ((‖u‖ ^ 2 : ℝ) : 𝕜) := by
    dsimp only [z]
    calc ⟪res, Sᴴ.toEuclideanLin u⟫_𝕜 = ⟪S.toEuclideanLin res, u⟫_𝕜 := by
          rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      _ = ⟪(S * U)ᴴ.toEuclideanLin (S.toEuclideanLin res), w⟫_𝕜 := by
          dsimp only [u]; rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = ⟪(S * U)ᴴ.toEuclideanLin u, w⟫_𝕜 := by rw [← hSU_eq]
      _ = ⟪u, u⟫_𝕜 := by
          dsimp only [u]; rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = ((‖u‖ ^ 2 : ℝ) : 𝕜) := by rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  rw [hopt_norm]
  by_cases hres0 : res = 0
  · have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp <| by
      have hsq : ((‖u‖ ^ 2 : ℝ) : 𝕜) = 0 := by rw [← hinner_res, hres0, inner_zero_left]
      exact_mod_cast hsq)
    have hw0 : w = 0 := by
      have hcoerc : (S * U).minSingularValue * ‖w‖ ≤ ‖u‖ := (S * U).minSingularValue_mul_norm_le w
      rw [hu0, norm_zero] at hcoerc
      exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg w))
    rw [hchat_eq, hw0, hres0, map_zero, sub_zero, norm_zero, mul_zero]
  · by_cases hw0 : w = 0
    · rw [hchat_eq, hw0, map_zero, zero_sub, norm_neg]
      have hσ_le : (S * U).minSingularValue ≤ ‖S‖ :=
        (S * U).minSingularValue_le_opNorm.trans (l2_opNorm_mul_isUnitaryCols_le S hU)
      exact (one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right ((one_le_div hσ).mpr hσ_le) (norm_nonneg res))
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hres_pos : 0 < ‖res‖ := norm_pos_iff.mpr hres0
      have hu_pos : 0 < ‖u‖ := (mul_pos hσ hw_pos).trans_le ((S * U).minSingularValue_mul_norm_le w)
      have he₁ : ‖((‖w‖⁻¹ : ℝ) : 𝕜) • U.toEuclideanLin w‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hw_pos), hU.norm_toEuclideanLin,
          inv_mul_cancel₀ hw_pos.ne']
      have he₂ : ‖((‖res‖⁻¹ : ℝ) : 𝕜) • res‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hres_pos),
          inv_mul_cancel₀ hres_pos.ne']
      have he_orth :
          ⟪((‖w‖⁻¹ : ℝ) : 𝕜) • U.toEuclideanLin w, ((‖res‖⁻¹ : ℝ) : 𝕜) • res⟫_𝕜 = 0 := by
        rw [inner_smul_left, inner_smul_right, horth_res w, mul_zero, mul_zero]
      have hterm {v : EuclideanSpace 𝕜 n} {c : ℝ} (hc : 0 < c)
          (hv : ⟪v, z⟫_𝕜 = ((‖u‖ ^ 2 : ℝ) : 𝕜)) :
          ‖⟪((c⁻¹ : ℝ) : 𝕜) • v, z⟫_𝕜‖ ^ 2 = ‖u‖ ^ 4 / c ^ 2 := by
        rw [inner_smul_left, RCLike.conj_ofReal, hv, ← RCLike.ofReal_mul, RCLike.norm_ofReal,
          abs_of_nonneg (by positivity), mul_pow, inv_pow, ← div_eq_inv_mul]; ring
      have hz_le : ‖z‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg z)
          ((l2_opNorm_conjTranspose S) ▸ Sᴴ.l2_opNorm_mulVec u) 2
      have hsum_u4 : ‖u‖ ^ 4 / ‖w‖ ^ 2 + ‖u‖ ^ 4 / ‖res‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [← hterm hw_pos hinner_w, ← hterm hres_pos hinner_res]
        exact (bessel_two_orthonormal he₁ he₂ he_orth z).trans hz_le
      have hsum_u2 : ‖u‖ ^ 2 / ‖w‖ ^ 2 + ‖u‖ ^ 2 / ‖res‖ ^ 2 ≤ ‖S‖ ^ 2 :=
        le_of_mul_le_mul_right (by linarith [hsum_u4,
          show (‖u‖ ^ 2 / ‖w‖ ^ 2 + ‖u‖ ^ 2 / ‖res‖ ^ 2) * ‖u‖ ^ 2 =
            ‖u‖ ^ 4 / ‖w‖ ^ 2 + ‖u‖ ^ 4 / ‖res‖ ^ 2 by ring]) (sq_pos_of_pos hu_pos)
      have hcoerc_sq : (S * U).minSingularValue ^ 2 * ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 :=
        (S * U).sq_minSingularValue_mul_norm_sq_le w
      have hlow1 : (S * U).minSingularValue ^ 2 ≤ ‖u‖ ^ 2 / ‖w‖ ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hw_pos)).mpr hcoerc_sq
      have hlow2 : (S * U).minSingularValue ^ 2 * (‖w‖ ^ 2 / ‖res‖ ^ 2) ≤ ‖u‖ ^ 2 / ‖res‖ ^ 2 := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hcoerc_sq (sq_nonneg ‖res‖)
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (div_nonneg (norm_nonneg S) hσ.le) (norm_nonneg res))).mp ?_
      rw [hchat_pyth, mul_pow, div_pow, mul_comm (‖S‖ ^ 2 / (S * U).minSingularValue ^ 2),
        mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hσ)]
      have hres2_ne : ‖res‖ ^ 2 ≠ 0 := (sq_pos_of_pos hres_pos).ne'
      rw [show (‖w‖ ^ 2 + ‖res‖ ^ 2) * (S * U).minSingularValue ^ 2 =
          ‖res‖ ^ 2 * ((S * U).minSingularValue ^ 2 * (1 + ‖w‖ ^ 2 / ‖res‖ ^ 2)) by
        field_simp; ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ‖res‖)

/-- **Sketched vector least-squares residual bound via an augmented orthonormal basis**: for any
unitary-column matrix `Utilde : Matrix n q 𝕜` whose column space contains both
`LinearMap.range B.toEuclideanLin` and `b`, with `0 < (S * Utilde).minSingularValue`,
`‖B c_hat - b‖₂ ≤ (‖S * Utilde‖₂ / (S * Utilde).minSingularValue) * ‖B c_opt - b‖₂`. -/
theorem norm_sketchedLeastSquares_sub_le_of_range_le {q : Type*} [Fintype q]
    [DecidableEq n] [DecidableEq r] [DecidableEq q]
    {B : Matrix n r 𝕜} {Utilde : Matrix n q 𝕜} (hUtilde : Utilde.IsUnitaryCols)
    (S : Matrix s n 𝕜) (b : EuclideanSpace 𝕜 n)
    (hB_range : LinearMap.range B.toEuclideanLin ≤ LinearMap.range Utilde.toEuclideanLin)
    (hb_mem : b ∈ LinearMap.range Utilde.toEuclideanLin)
    (hσ : 0 < (S * Utilde).minSingularValue)
    {c_opt c_hat : EuclideanSpace 𝕜 r}
    (hc_hat : (S * B).IsLeastSquaresSol (S.toEuclideanLin b) c_hat) :
    ‖B.toEuclideanLin c_hat - b‖ ≤
      (‖S * Utilde‖ / (S * Utilde).minSingularValue) * ‖B.toEuclideanLin c_opt - b‖ := by
  obtain ⟨z_hat, hz_hat⟩ := Submodule.sub_mem _ (hB_range ⟨c_hat, rfl⟩) hb_mem
  obtain ⟨z_opt, hz_opt⟩ := Submodule.sub_mem _ (hB_range ⟨c_opt, rfl⟩) hb_mem
  have hchain :
      (S * Utilde).minSingularValue * ‖B.toEuclideanLin c_hat - b‖ ≤
        ‖S * Utilde‖ * ‖B.toEuclideanLin c_opt - b‖ := by
    calc (S * Utilde).minSingularValue * ‖B.toEuclideanLin c_hat - b‖
        = (S * Utilde).minSingularValue * ‖z_hat‖ := by rw [← hz_hat, hUtilde.norm_toEuclideanLin]
      _ ≤ ‖(S * Utilde).toEuclideanLin z_hat‖ := (S * Utilde).minSingularValue_mul_norm_le z_hat
      _ = ‖(S * B).toEuclideanLin c_hat - S.toEuclideanLin b‖ := by
          rw [toEuclideanLin_mul_apply, hz_hat, map_sub, toEuclideanLin_mul_apply]
      _ ≤ ‖(S * B).toEuclideanLin c_opt - S.toEuclideanLin b‖ := hc_hat c_opt
      _ = ‖(S * Utilde).toEuclideanLin z_opt‖ := by
          rw [toEuclideanLin_mul_apply S Utilde z_opt, hz_opt, map_sub, toEuclideanLin_mul_apply]
      _ ≤ ‖S * Utilde‖ * ‖z_opt‖ := (S * Utilde).l2_opNorm_mulVec z_opt
      _ = ‖S * Utilde‖ * ‖B.toEuclideanLin c_opt - b‖ := by
          rw [← hz_opt, hUtilde.norm_toEuclideanLin]
  rw [div_mul_eq_mul_div, le_div_iff₀ hσ, mul_comm]; exact hchain

end SketchedVectorLeastSquares

/-! ### 4. Sketched matrix least squares, Rayleigh–Ritz perturbation, and symmetrization -/

section SketchedMatrixLeastSquares

open scoped Matrix.Norms.Frobenius

variable {𝕜 n r s k : Type*} [RCLike 𝕜] [Fintype n] [Fintype r] [Fintype s] [Fintype k]

/-- **Sketched Frobenius matrix least-squares residual bound (Bessel form)**: column-by-column
Frobenius lift of `Matrix.norm_sketchedLeastSquares_sub_le_div_minSingularValue`. -/
theorem frobenius_norm_sketchedMatrixLeastSquares_sub_le_div_minSingularValue
    [DecidableEq n] [DecidableEq r]
    {B U : Matrix n r 𝕜} {H : Matrix r r 𝕜} (hU : U.IsUnitaryCols) (hH : IsUnit H)
    (hBUH : B = U * H) (S : Matrix s n 𝕜) (Y : Matrix n k 𝕜)
    (hσ : 0 < (S * U).minSingularValue) {M_opt M_hat : Matrix r k 𝕜}
    (hM_opt : B.IsMatrixLeastSquaresSol Y M_opt)
    (hM_hat : (S * B).IsMatrixLeastSquaresSol (S * Y) M_hat) :
    ‖B * M_hat - Y‖ ≤
      (‖S.toEuclideanLin.toContinuousLinearMap‖ / (S * U).minSingularValue) * ‖B * M_opt - Y‖ := by
  have hcol_opt := isMatrixLeastSquaresSol_iff_forall_col.mp hM_opt
  have hcol_hat := isMatrixLeastSquaresSol_iff_forall_col.mp hM_hat
  refine frobenius_norm_le_of_forall_norm_col_le fun j ↦ ?_
  rw [toEuclideanLin_col_sub, toEuclideanLin_col_sub]
  have hSY_col : WithLp.toLp 2 ((S * Y).col j) = S.toEuclideanLin (WithLp.toLp 2 (Y.col j)) :=
    WithLp.ofLp_injective 2 (col_mul_eq_mulVec_col (M := S) (N := Y) (i := j))
  exact norm_sketchedLeastSquares_sub_le_div_minSingularValue hU hH hBUH S
    (WithLp.toLp 2 (Y.col j)) hσ (hcol_opt j) (hSY_col ▸ hcol_hat j)

/-- **Sketched Frobenius matrix least-squares residual bound (augmented-basis form)**:
column-by-column Frobenius lift of `Matrix.norm_sketchedLeastSquares_sub_le_of_range_le`. -/
theorem frobenius_norm_sketchedMatrixLeastSquares_sub_le_of_range_le {q : Type*} [Fintype q]
    [DecidableEq r] [DecidableEq k] [DecidableEq q]
    {B : Matrix n r 𝕜} {Utilde : Matrix n q 𝕜} (hUtilde : Utilde.IsUnitaryCols)
    (S : Matrix s n 𝕜) (Y : Matrix n k 𝕜)
    (hB_range : LinearMap.range B.toEuclideanLin ≤ LinearMap.range Utilde.toEuclideanLin)
    (hY_range : LinearMap.range Y.toEuclideanLin ≤ LinearMap.range Utilde.toEuclideanLin)
    (hσ : 0 < (S * Utilde).minSingularValue) {M_opt M_hat : Matrix r k 𝕜}
    (hM_hat : (S * B).IsMatrixLeastSquaresSol (S * Y) M_hat) :
    ‖B * M_hat - Y‖ ≤
      (‖(S * Utilde).toEuclideanLin.toContinuousLinearMap‖ / (S * Utilde).minSingularValue) *
        ‖B * M_opt - Y‖ := by
  classical
  have hcol_hat := isMatrixLeastSquaresSol_iff_forall_col.mp hM_hat
  refine frobenius_norm_le_of_forall_norm_col_le fun j ↦ ?_
  rw [toEuclideanLin_col_sub, toEuclideanLin_col_sub]
  have hY_mem : WithLp.toLp 2 (Y.col j) ∈ LinearMap.range Utilde.toEuclideanLin :=
    hY_range ⟨EuclideanSpace.single j 1, WithLp.ofLp_injective 2 <| by
      simp [toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]⟩
  have hSY_col : WithLp.toLp 2 ((S * Y).col j) = S.toEuclideanLin (WithLp.toLp 2 (Y.col j)) :=
    WithLp.ofLp_injective 2 (col_mul_eq_mulVec_col (M := S) (N := Y) (i := j))
  exact norm_sketchedLeastSquares_sub_le_of_range_le hUtilde S (WithLp.toLp 2 (Y.col j))
    hB_range hY_mem hσ (c_opt := WithLp.toLp 2 (M_opt.col j)) (hSY_col ▸ hcol_hat j)

/-- **Sharp sketched Rayleigh–Ritz projection error bound (Pythagorean form)**: if `X = Q * R`
with `Q.IsUnitaryCols` and `IsUnit R`, `0 < (S * Q).minSingularValue`, `M` is the exact
Rayleigh–Ritz minimizer `X.IsMatrixLeastSquaresSol (A * X) M`, and `M_hat` is the sketched
minimizer `(S * X).IsMatrixLeastSquaresSol (S * A * X) M_hat`, then
`‖M - M_hat‖_F ≤ (‖X‖₂ / σ_min(X)) * (‖S‖₂ / σ_min(S * Q)) * ‖(1 - Q * Qᴴ) * A * Q‖_F`. -/
theorem frobenius_norm_rayleighRitz_sub_sketched_le_sharp [DecidableEq n] [DecidableEq r]
    {X Q : Matrix n r 𝕜} {R : Matrix r r 𝕜} (hQ : Q.IsUnitaryCols) (hR : IsUnit R)
    (hXQR : X = Q * R) (A : Matrix n n 𝕜) (S : Matrix s n 𝕜)
    (hσ_SQ : 0 < (S * Q).minSingularValue) {M M_hat : Matrix r r 𝕜}
    (hM : X.IsMatrixLeastSquaresSol (A * X) M)
    (hM_hat : (S * X).IsMatrixLeastSquaresSol (S * A * X) M_hat) :
    ‖M - M_hat‖ ≤
      (‖X.toEuclideanLin.toContinuousLinearMap‖ / X.minSingularValue) *
        (‖S.toEuclideanLin.toContinuousLinearMap‖ / (S * Q).minSingularValue) *
          ‖(1 - Q * Qᴴ) * A * Q‖ := by
  have hdetR : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hR_inj : Function.Injective R.toEuclideanLin := fun x y hxy ↦ by
    have hmul := congrArg R⁻¹.toEuclideanLin hxy
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, nonsing_inv_mul R hdetR] at hmul
    simpa [toEuclideanLin, toLpLin_one] using hmul
  have hσ_R : 0 < R.minSingularValue :=
    R.minSingularValue_pos_iff.mpr ⟨((S * Q).minSingularValue_pos_iff.mp hσ_SQ).1, hR_inj⟩
  have hσ_X : X.minSingularValue = R.minSingularValue := by rw [hXQR, hQ.minSingularValue_mul]
  have hnorm_X : ‖X.toEuclideanLin.toContinuousLinearMap‖ =
      ‖R.toEuclideanLin.toContinuousLinearMap‖ := by
    open scoped Matrix.Norms.L2Operator in exact hXQR ▸ hQ.l2_opNorm_mul R
  let N : Matrix r r 𝕜 := R * M * R⁻¹
  let N_hat : Matrix r r 𝕜 := R * M_hat * R⁻¹
  have hconj (T : Matrix r r 𝕜) : T = R⁻¹ * (R * T * R⁻¹) * R := by
    simp only [Matrix.mul_assoc, nonsing_inv_mul R hdetR, Matrix.mul_one]
    rw [← Matrix.mul_assoc R⁻¹, nonsing_inv_mul R hdetR, Matrix.one_mul]
  have hN : Q.IsMatrixLeastSquaresSol (A * Q) N := by
    rw [isMatrixLeastSquaresSol_mul_right_iff (B := Q) (Y := A * Q) hR, ← hconj M,
      Matrix.mul_assoc A, ← hXQR]; exact hM
  have hN_hat : (S * Q).IsMatrixLeastSquaresSol (S * (A * Q)) N_hat := by
    rw [isMatrixLeastSquaresSol_mul_right_iff (B := S * Q) (Y := S * (A * Q)) hR, ← hconj M_hat]
    simpa only [hXQR, Matrix.mul_assoc] using hM_hat
  have hres_opt : Q * N - A * Q = -((1 - Q * Qᴴ) * A * Q) := by
    rw [hQ.isMatrixLeastSquaresSol_iff.mp hN, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,
      neg_sub]; simp only [Matrix.mul_assoc]
  have hres_bound :
      ‖Q * N_hat - A * Q‖ ≤
        (‖S.toEuclideanLin.toContinuousLinearMap‖ / (S * Q).minSingularValue) *
          ‖(1 - Q * Qᴴ) * A * Q‖ := by
    have hb := frobenius_norm_sketchedMatrixLeastSquares_sub_le_div_minSingularValue
      (B := Q) (U := Q) (H := 1) hQ isUnit_one (Matrix.mul_one Q).symm S (A * Q) hσ_SQ hN hN_hat
    rwa [hres_opt, norm_neg] at hb
  have hpyth_N : ‖N - N_hat‖ ≤ ‖Q * N_hat - A * Q‖ := by
    have horth : ⟪Q * (N_hat - N), Q * N - A * Q⟫_𝕜 = 0 := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc,
        isMatrixLeastSquaresSol_iff_normal_eq.mp hN, Matrix.mul_zero, trace_zero]
    have hsq : ‖Q * N_hat - A * Q‖ ^ 2 = ‖N - N_hat‖ ^ 2 + ‖Q * N - A * Q‖ ^ 2 := by
      rw [show Q * N_hat - A * Q = Q * (N_hat - N) + (Q * N - A * Q) by rw [Matrix.mul_sub]; abel,
        norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero, hQ.frobenius_norm_mul_left,
        norm_sub_rev]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖Q * N - A * Q‖])
  calc
    ‖M - M_hat‖ = ‖R⁻¹ * (N - N_hat) * R‖ := by
        rw [hconj M, hconj M_hat, ← Matrix.sub_mul, ← Matrix.mul_sub]
    _ ≤ ‖R⁻¹ * (N - N_hat)‖ * ‖R.toEuclideanLin.toContinuousLinearMap‖ :=
      frobenius_norm_mul_le_mul_opNorm _ R
    _ ≤ (‖R⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖N - N_hat‖) *
        ‖R.toEuclideanLin.toContinuousLinearMap‖ :=
      mul_le_mul_of_nonneg_right (frobenius_norm_mul_le_opNorm_mul R⁻¹ _) (norm_nonneg _)
    _ ≤ (R.minSingularValue⁻¹ * ‖N - N_hat‖) * ‖R.toEuclideanLin.toContinuousLinearMap‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (opNorm_inv_le_inv_minSingularValue hR hσ_R) (norm_nonneg _))
        (norm_nonneg _)
    _ = (‖X.toEuclideanLin.toContinuousLinearMap‖ / X.minSingularValue) * ‖N - N_hat‖ := by
      rw [hσ_X, hnorm_X, div_eq_mul_inv]; ring
    _ ≤ _ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpyth_N.trans hres_bound)
        (div_nonneg (norm_nonneg _) (hσ_X ▸ hσ_R.le))

/-- **Sketched Rayleigh–Ritz projection error bound**: under the hypotheses of
`Matrix.frobenius_norm_rayleighRitz_sub_sketched_le_sharp`,
`‖M - M_hat‖_F ≤ (‖X‖₂ / σ_min(X)) * (‖S‖₂ / σ_min(S * Q) + 1) * ‖(1 - Q * Qᴴ) * A * Q‖_F`. -/
theorem frobenius_norm_rayleighRitz_sub_sketched_le [DecidableEq n] [DecidableEq r]
    {X Q : Matrix n r 𝕜} {R : Matrix r r 𝕜} (hQ : Q.IsUnitaryCols) (hR : IsUnit R)
    (hXQR : X = Q * R) (A : Matrix n n 𝕜) (S : Matrix s n 𝕜)
    (hσ_SQ : 0 < (S * Q).minSingularValue) {M M_hat : Matrix r r 𝕜}
    (hM : X.IsMatrixLeastSquaresSol (A * X) M)
    (hM_hat : (S * X).IsMatrixLeastSquaresSol (S * A * X) M_hat) :
    ‖M - M_hat‖ ≤
      (‖X.toEuclideanLin.toContinuousLinearMap‖ / X.minSingularValue) *
        (‖S.toEuclideanLin.toContinuousLinearMap‖ / (S * Q).minSingularValue + 1) *
          ‖(1 - Q * Qᴴ) * A * Q‖ :=
  (frobenius_norm_rayleighRitz_sub_sketched_le_sharp hQ hR hXQR A S hσ_SQ hM hM_hat).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (div_nonneg (norm_nonneg _) X.minSingularValue_nonneg))
      (norm_nonneg _))

/-- **Pythagorean Hermitian–skew-Hermitian Frobenius splitting**: if `M : Matrix r r 𝕜` is
Hermitian (`M.IsHermitian`), then for every `M_hat : Matrix r r 𝕜`,
`‖M - M_hat‖_F ^ 2 = ‖M - (1 / 2 : 𝕜) • (M_hat + M_hatᴴ)‖_F ^ 2 +
  ‖(1 / 2 : 𝕜) • (M_hat - M_hatᴴ)‖_F ^ 2`. -/
theorem IsHermitian.frobenius_norm_sq_sub_eq_symm_add_skew {M : Matrix r r 𝕜}
    (hM : M.IsHermitian) (M_hat : Matrix r r 𝕜) :
    ‖M - M_hat‖ ^ 2 =
      ‖M - (1 / 2 : 𝕜) • (M_hat + M_hatᴴ)‖ ^ 2 + ‖(1 / 2 : 𝕜) • (M_hat - M_hatᴴ)‖ ^ 2 := by
  let Hpart : Matrix r r 𝕜 := M - (1 / 2 : 𝕜) • (M_hat + M_hatᴴ)
  let Spart : Matrix r r 𝕜 := (1 / 2 : 𝕜) • (M_hatᴴ - M_hat)
  have hhalf : star (1 / 2 : 𝕜) = (1 / 2 : 𝕜) := by rw [one_div, star_inv₀, star_ofNat]
  have hH_herm : Hpartᴴ = Hpart := by
    simp only [Hpart, conjTranspose_sub, conjTranspose_smul, conjTranspose_add,
      conjTranspose_conjTranspose, hM.eq, hhalf, add_comm]
  have hS_skew : Spartᴴ = -Spart := by
    simp only [Spart, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, hhalf,
      ← smul_neg, neg_sub]
  have hre0 : RCLike.re ⟪Hpart, Spart⟫_𝕜 = 0 := by
    have hneg : (starRingEnd 𝕜) ⟪Hpart, Spart⟫_𝕜 = -⟪Hpart, Spart⟫_𝕜 := by
      calc (starRingEnd 𝕜) ⟪Hpart, Spart⟫_𝕜 = (Spartᴴ * Hpart).trace := by
            rw [inner_conj_symm, frobenius_inner_eq_trace_conjTranspose_mul]
        _ = -(Hpartᴴ * Spart).trace := by
            rw [hS_skew, Matrix.neg_mul, trace_neg, trace_mul_comm, hH_herm]
        _ = -⟪Hpart, Spart⟫_𝕜 := by rw [frobenius_inner_eq_trace_conjTranspose_mul]
    have hre := congrArg RCLike.re hneg; rw [RCLike.conj_re, map_neg] at hre; linarith
  have hsplit : M - M_hat = Hpart + Spart := by
    ext i j; simp only [Hpart, Spart, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  rw [hsplit, norm_add_sq (𝕜 := 𝕜), hre0, mul_zero, add_zero,
    show Spart = -((1 / 2 : 𝕜) • (M_hat - M_hatᴴ)) by simp only [Spart, ← smul_neg, neg_sub],
    norm_neg]

/-- **Hermitian symmetrization Frobenius optimality**: if `M : Matrix r r 𝕜` is Hermitian, then
symmetrizing any approximation `M_hat` never increases its Frobenius error:
`‖M - (1 / 2 : 𝕜) • (M_hat + M_hatᴴ)‖_F ≤ ‖M - M_hat‖_F`. -/
theorem IsHermitian.frobenius_norm_sub_symmPart_le {M : Matrix r r 𝕜}
    (hM : M.IsHermitian) (M_hat : Matrix r r 𝕜) :
    ‖M - (1 / 2 : 𝕜) • (M_hat + M_hatᴴ)‖ ≤ ‖M - M_hat‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [hM.frobenius_norm_sq_sub_eq_symm_add_skew M_hat]
    linarith [sq_nonneg ‖(1 / 2 : 𝕜) • (M_hat - M_hatᴴ)‖]

end SketchedMatrixLeastSquares

/-! ### 5. Concrete `[Nontrivial]` witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- Positive witness for `Matrix.IsMatrixLeastSquaresSol` on `Matrix (Fin 2) (Fin 2) ℝ`:
`A = diag(1, 0)` with unachievable `B` admits a nonzero minimizer `M` with `A * M ≠ B`. -/
theorem exists_isMatrixLeastSquaresSol_fin_two :
    ∃ A B M : Matrix (Fin 2) (Fin 2) ℝ,
      A ≠ 0 ∧ M ≠ 0 ∧ A * M ≠ B ∧ A.IsMatrixLeastSquaresSol B M := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨A, B, M, fun h0 ↦ by simpa [A] using congrFun (congrFun h0 0) 0,
    fun h0 ↦ by simpa [M] using congrFun (congrFun h0 0) 0,
    fun heq ↦ by have h10 := congrFun (congrFun heq 1) 0; simp [A, B, M, Matrix.mul_apply] at h10,
    isMatrixLeastSquaresSol_iff_normal_eq.mpr <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, M, Matrix.mul_apply]⟩

/-- Negative witness for `Matrix.IsMatrixLeastSquaresSol` on `Matrix (Fin 2) (Fin 2) ℝ`: `0` is
not a Frobenius least-squares minimizer for `(1, 1)`. -/
theorem exists_not_isMatrixLeastSquaresSol_fin_two :
    ∃ A B M : Matrix (Fin 2) (Fin 2) ℝ, ¬ A.IsMatrixLeastSquaresSol B M := by
  refine ⟨1, 1, 0, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun (isMatrixLeastSquaresSol_iff_normal_eq.mp h) 0) 0; simp at h00

/-- **Sharpness witness for sketched vector least squares on `Fin 2` over `ℝ`**: taking
`B = [1; 0]`, `b = [0, 1]`, and `S = [1, 1]`, we have `B.IsUnitaryCols`,
`0 < (S * B).minSingularValue`, exact minimizer `c_opt = [0]`, and sketched minimizer `c_hat = [1]`
with `c_hat ≠ c_opt`, attaining exact equality
`‖B c_hat - b‖₂ = (‖S‖₂ / (S * B).minSingularValue) * ‖B c_opt - b‖₂ = √2`. -/
theorem sketchedLeastSquares_bound_sharp_fin_two :
    open scoped Matrix.Norms.L2Operator in
    ∃ (B : Matrix (Fin 2) (Fin 1) ℝ) (S : Matrix (Fin 1) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (c_opt c_hat : EuclideanSpace ℝ (Fin 1)),
      B.IsUnitaryCols ∧ 0 < (S * B).minSingularValue ∧ B.IsLeastSquaresSol b c_opt ∧
        (S * B).IsLeastSquaresSol (S.toEuclideanLin b) c_hat ∧ c_hat ≠ c_opt ∧
        ‖B.toEuclideanLin c_hat - b‖ =
          (‖S‖ / (S * B).minSingularValue) * ‖B.toEuclideanLin c_opt - b‖ := by
  open scoped Matrix.Norms.L2Operator in
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let S : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else 1)
  let c_opt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 0)
  let c_hat : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
  have hB : B.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [B, Matrix.mul_apply]
  have hSB : S * B = 1 := by ext i j; fin_cases i; fin_cases j; simp [S, B, Matrix.mul_apply]
  have hσ_SB : (S * B).minSingularValue = 1 := by
    rw [hSB, minSingularValue_def, Fintype.card_fin, Nat.sub_self,
      ← l2_opNorm_eq_singularValues_zero, l2_opNorm_def]
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simp [toEuclideanLin, toLpLin_one]) ?_
    have h1 := (1 : Matrix (Fin 1) (Fin 1) ℝ).l2_opNorm_mulVec c_hat
    rw [l2_opNorm_def] at h1
    simpa [show ‖c_hat‖ = 1 by simp [c_hat, EuclideanSpace.norm_eq], one_mulVec] using h1
  have hnorm_S : ‖S‖ = Real.sqrt 2 := (sq_eq_sq₀ (norm_nonneg S) (Real.sqrt_nonneg 2)).mp <| by
    have h1 : ‖S‖ * ‖S‖ = ‖S * Sᴴ‖ := by
      rw [← l2_opNorm_conjTranspose S, ← l2_opNorm_conjTranspose_mul_self Sᴴ,
        conjTranspose_conjTranspose]
    have hSS : S * Sᴴ = diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [S, Matrix.mul_apply]
    rw [← sq] at h1; rw [h1, hSS, l2_opNorm_diagonal, Real.sq_sqrt (by norm_num)]
    simp [Pi.norm_def]
  have hnorm_opt : ‖B.toEuclideanLin c_opt - b‖ = 1 := by
    rw [show B.toEuclideanLin c_opt - b = -b from WithLp.ofLp_injective 2 <| by
      ext i; fin_cases i <;> simp [B, b, c_opt, toLpLin_apply, mulVec, dotProduct],
      norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [b]
  have hnorm_hat : ‖B.toEuclideanLin c_hat - b‖ = Real.sqrt 2 := by
    rw [show B.toEuclideanLin c_hat - b =
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else -1) from WithLp.ofLp_injective 2 <| by
      ext i; fin_cases i <;> simp [B, b, c_hat, toLpLin_apply, mulVec, dotProduct],
      EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  refine ⟨B, S, b, c_opt, c_hat, hB, by rw [hσ_SB]; exact zero_lt_one,
    isLeastSquaresSol_iff_normal_mulVec.mpr (by
      ext i; fin_cases i; simp [B, b, c_opt, mulVec, dotProduct, Matrix.mul_apply]),
    isLeastSquaresSol_iff_normal_mulVec.mpr (by
      rw [hSB]; ext i; fin_cases i; simp [S, b, c_hat, toLpLin_apply, mulVec, dotProduct]),
    fun h ↦ by simpa [c_hat, c_opt] using congrFun (congrArg WithLp.ofLp h) 0, ?_⟩
  rw [hnorm_hat, hnorm_S, hσ_SB, hnorm_opt, div_one, mul_one]

/-- Strict-improvement witness for Hermitian symmetrization on `Matrix (Fin 2) (Fin 2) ℝ`: for
`M = 1` and the upper-triangular shear `M_hat = [[1, 1], [0, 1]]`,
`‖M - (1 / 2 : ℝ) • (M_hat + M_hatᴴ)‖_F < ‖M - M_hat‖_F`. -/
theorem exists_hermitian_symmPart_strict_lt_fin_two :
    open scoped Matrix.Norms.Frobenius in
    ∃ M M_hat : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsHermitian ∧ ‖M - (1 / 2 : ℝ) • (M_hat + M_hatᴴ)‖ < ‖M - M_hat‖ := by
  open scoped Matrix.Norms.Frobenius in
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let M_hat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0
  refine ⟨M, M_hat, isHermitian_one, ?_⟩
  have hskew_pos : 0 < ‖(1 / 2 : ℝ) • (M_hat - M_hatᴴ)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by
      have h01 := congrFun (congrFun h0 0) 1; simp [M_hat, Function.swap] at h01)
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [isHermitian_one.frobenius_norm_sq_sub_eq_symm_add_skew M_hat]; linarith

end FinTwoWitnesses

end Matrix
