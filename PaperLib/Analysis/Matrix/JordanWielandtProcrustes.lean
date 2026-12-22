module

public import PaperLib.Analysis.Matrix.JordanWielandtSpectrum
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Symmetric and Jordan–Wielandt Procrustes Subspace Perturbation

Davis–Kahan factor-1 Procrustes alignment, eigenvalue commutator bounds, canonical top-`r`
singular-value constructions, and Jordan–Wielandt block-dilation perturbation theory for real
matrices in `namespace Matrix` under standard Lean axioms.

## References

* Tianming Wang, Ke Wei, *Leave-One-Out Analysis for Nonconvex Robust Matrix Completion with
  General Thresholding Functions*, arXiv:2407.19446 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

section PrivateHelpers

private lemma toEuclideanLin_coord' {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl
private lemma mul_toEuclideanLin_eq' {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm
private lemma one_toEuclideanLin_apply' {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
private lemma inner_toEuclideanLin_transpose' {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ m) : ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
private lemma inner_diagonal_conj_eq {k : Type*} {r : ℕ} [Fintype k] [DecidableEq k]
    (A : Matrix k (Fin r) ℝ) (f : Fin r → ℝ) (x : EuclideanSpace ℝ k) :
    ⟪x, (A * diagonal f * Aᵀ).toEuclideanLin x⟫_ℝ =
      ∑ i : Fin r, f i * ((Aᵀ.toEuclideanLin x).ofLp i) ^ 2 := by
  rw [mul_toEuclideanLin_eq', mul_toEuclideanLin_eq', real_inner_comm,
    inner_toEuclideanLin_transpose', real_inner_comm]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_coord',
    Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma isHermitian_of_transpose_eq {d : Type*} {A : Matrix d d ℝ} (hA : Aᵀ = A) :
    A.IsHermitian := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
private lemma transpose_eq_of_isHermitian {d : Type*} {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    Aᵀ = A := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
private lemma spectralNorm_blockDilation_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    spectralNorm (blockDilation X) = spectralNorm X := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm, l2_opNorm_blockDilation]
private lemma spectralNorm_diagonal_le_of_abs_le {r : ℕ} {d : Fin r → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ k, |d k| ≤ c) : spectralNorm (diagonal d) ≤ c := by
  refine (spectralNorm_le_iff hc).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [toEuclideanLin_coord', Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd k) 2) (sq_nonneg _)
private lemma half_inv_sqrt_two_mul_self : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
  have hsq := Real.mul_self_sqrt zero_le_two; field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
  linarith
private lemma fromRows_frobenius_sq {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A₁ : Matrix m₁ n ℝ) (A₂ : Matrix m₂ n ℝ) :
    open scoped Matrix.Norms.Frobenius in ‖fromRows A₁ A₂‖ ^ 2 = ‖A₁‖ ^ 2 + ‖A₂‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in classical
  simp only [frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_fromRows,
    fromCols_mul_fromRows, trace_add]

end PrivateHelpers

/-! ### 1. Orthogonal Procrustes SVD Rotation and Projection Error Bounds -/

section ProcrustesRotation

variable {d : Type*} [Fintype d] {r : ℕ} {F Ftilde : Matrix d (Fin r) ℝ}
  {A_H B_H : Matrix (Fin r) (Fin r) ℝ} {σ_H : Fin r → ℝ}

private lemma one_sub_mul_transpose_svd [DecidableEq d] (hF : F.IsOrthonormalCols)
    (hFt : Ftilde.IsOrthonormalCols) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) :
    ((1 - Ftilde * Ftildeᵀ) * F)ᵀ * ((1 - Ftilde * Ftildeᵀ) * F) =
      A_H * diagonal (fun k ↦ 1 - σ_H k ^ 2) * A_Hᵀ := by
  have hidem : (Ftilde * Ftildeᵀ) * (Ftilde * Ftildeᵀ) = Ftilde * Ftildeᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ftildeᵀ, isOrthonormalCols_iff.mp hFt, Matrix.one_mul]
  have hproj : (1 - Ftilde * Ftildeᵀ)ᵀ * (1 - Ftilde * Ftildeᵀ) = 1 - Ftilde * Ftildeᵀ := by
    rw [transpose_sub, transpose_one, transpose_mul, transpose_transpose, sub_mul, mul_sub,
      mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hidem]; abel
  have hgram : ((1 - Ftilde * Ftildeᵀ) * F)ᵀ * ((1 - Ftilde * Ftildeᵀ) * F) =
      1 - (Fᵀ * Ftilde) * (Fᵀ * Ftilde)ᵀ := by
    calc ((1 - Ftilde * Ftildeᵀ) * F)ᵀ * ((1 - Ftilde * Ftildeᵀ) * F)
        = Fᵀ * ((1 - Ftilde * Ftildeᵀ)ᵀ * (1 - Ftilde * Ftildeᵀ)) * F := by
            simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 - (Fᵀ * Ftilde) * (Fᵀ * Ftilde)ᵀ := by
            rw [hproj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, isOrthonormalCols_iff.mp hF,
              transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
  have hprod : (A_H * diagonal σ_H * B_Hᵀ) * (A_H * diagonal σ_H * B_Hᵀ)ᵀ =
      A_H * diagonal (fun k ↦ σ_H k ^ 2) * A_Hᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      Matrix.mul_assoc A_H, ← Matrix.mul_assoc B_Hᵀ, hBH, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal σ_H), diagonal_mul_diagonal,
      show (fun k ↦ σ_H k * σ_H k) = (fun k ↦ σ_H k ^ 2) from funext fun k ↦ (sq _).symm]
    simp only [Matrix.mul_assoc]
  have hdiag : diagonal (fun k ↦ 1 - σ_H k ^ 2) = 1 - diagonal (fun k ↦ σ_H k ^ 2) := by
    ext i j; by_cases hij : i = j <;> simp [diagonal, hij]
  rw [hgram, hSVD, hprod, hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    mul_eq_one_comm.mp hAH]
private lemma svdPolar_sub_gram (hAH : A_Hᵀ * A_H = 1) :
    (A_H * B_Hᵀ - A_H * diagonal σ_H * B_Hᵀ)ᵀ * (A_H * B_Hᵀ - A_H * diagonal σ_H * B_Hᵀ) =
      B_H * diagonal (fun k ↦ (1 - σ_H k) ^ 2) * B_Hᵀ := by
  have hdiag : diagonal (fun k ↦ 1 - σ_H k) = 1 - diagonal σ_H := by
    ext i j; by_cases hij : i = j <;> simp [diagonal, hij]
  rw [show A_H * B_Hᵀ - A_H * diagonal σ_H * B_Hᵀ = A_H * diagonal (fun k ↦ 1 - σ_H k) * B_Hᵀ
    from by rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc A_Hᵀ, hAH, Matrix.one_mul]
  rw [← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
    show (fun k ↦ (1 - σ_H k) * (1 - σ_H k)) = (fun k ↦ (1 - σ_H k) ^ 2) from
      funext fun k ↦ (sq _).symm]
private lemma sub_mul_svdPolar_gram (hF : F.IsOrthonormalCols) (hFt : Ftilde.IsOrthonormalCols)
    (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) :
    (Ftilde - F * (A_H * B_Hᵀ))ᵀ * (Ftilde - F * (A_H * B_Hᵀ)) =
      B_H * diagonal (fun k ↦ 2 * (1 - σ_H k)) * B_Hᵀ := by
  let G := A_H * B_Hᵀ
  have hG : Gᵀ * G = 1 := by
    simp only [G, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc A_Hᵀ,
      hAH, Matrix.one_mul, mul_eq_one_comm.mp hBH]
  have hGtH : Gᵀ * (Fᵀ * Ftilde) = B_H * diagonal σ_H * B_Hᵀ := by
    simp only [G, transpose_mul, transpose_transpose, hSVD, Matrix.mul_assoc,
      ← Matrix.mul_assoc A_Hᵀ, hAH, Matrix.one_mul]
  have hHtG : Ftildeᵀ * F * G = B_H * diagonal σ_H * B_Hᵀ := by
    rw [← transpose_transpose F, ← transpose_mul, hSVD]
    simp only [G, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc A_Hᵀ, hAH, Matrix.one_mul]
  have hexp : (Ftilde - F * G)ᵀ * (Ftilde - F * G) =
      (1 + 1) - (Ftildeᵀ * F * G + Gᵀ * (Fᵀ * Ftilde)) := by
    rw [transpose_sub, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      isOrthonormalCols_iff.mp hFt, Matrix.mul_assoc Gᵀ Fᵀ Ftilde,
      show Gᵀ * Fᵀ * (F * G) = Gᵀ * ((Fᵀ * F) * G) by simp only [Matrix.mul_assoc],
      isOrthonormalCols_iff.mp hF, Matrix.one_mul, hG, ← Matrix.mul_assoc Ftildeᵀ F G]; abel
  have h11 : (1 + 1 : Matrix (Fin r) (Fin r) ℝ) = B_H * (1 + 1) * B_Hᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, mul_eq_one_comm.mp hBH]
  rw [hexp, hHtG, hGtH, h11, ← Matrix.add_mul (B_H * diagonal σ_H),
    ← Matrix.mul_add B_H (diagonal σ_H), ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 1; congr 1; ext i j; by_cases hij : i = j <;> simp [diagonal, hij]; linarith
open scoped Matrix.Norms.Frobenius in
private lemma frobenius_le_mul_of_svd_diag {m' : Type*} [Fintype m']
    {M : Matrix m' (Fin r) ℝ} {Y : Matrix d (Fin r) ℝ} {A B : Matrix (Fin r) (Fin r) ℝ}
    {a b : Fin r → ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1)
    (hM : Mᵀ * M = B * diagonal a * Bᵀ) (hY : Yᵀ * Y = A * diagonal b * Aᵀ)
    (hab : ∀ k, a k ≤ c ^ 2 * b k) : ‖M‖ ≤ c * ‖Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self, hM, hY, trace_mul_cycle, hB, Matrix.one_mul,
    trace_mul_cycle, hA, Matrix.one_mul, trace_diagonal, trace_diagonal, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ hab k
private lemma spectralNorm_le_mul_of_svd_diag {m' : Type*} [Fintype m']
    {M : Matrix m' (Fin r) ℝ} {Y : Matrix d (Fin r) ℝ} {A B : Matrix (Fin r) (Fin r) ℝ}
    {a b : Fin r → ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1)
    (hM : Mᵀ * M = B * diagonal a * Bᵀ) (hY : Yᵀ * Y = A * diagonal b * Aᵀ)
    (hab : ∀ k, a k ≤ c ^ 2 * b k) : spectralNorm M ≤ c * spectralNorm Y := by
  classical
  refine (spectralNorm_le_iff (mul_nonneg hc (spectralNorm_nonneg Y))).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hc (spectralNorm_nonneg Y))
      (norm_nonneg _))).mp ?_
  let y : EuclideanSpace ℝ (Fin r) := Bᵀ.toEuclideanLin x
  have hBt : Bᵀ.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff, transpose_transpose]; exact mul_eq_one_comm.mp hB
  have hY_op := pow_le_pow_left₀ (norm_nonneg _)
    (norm_toEuclideanLin_le_spectralNorm Y (A.toEuclideanLin y)) 2
  rw [(isOrthonormalCols_iff.mpr hA).norm_toEuclideanLin, hBt.norm_toEuclideanLin x,
    mul_pow] at hY_op
  calc ‖M.toEuclideanLin x‖ ^ 2
      = ∑ k : Fin r, a k * (y.ofLp k) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose',
            ← mul_toEuclideanLin_eq' Mᵀ M x, hM, inner_diagonal_conj_eq]
    _ ≤ ∑ k : Fin r, c ^ 2 * b k * (y.ofLp k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hab k) (sq_nonneg _)
    _ = c ^ 2 * ‖Y.toEuclideanLin (A.toEuclideanLin y)‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose',
            ← mul_toEuclideanLin_eq' Yᵀ Y (A.toEuclideanLin y), hY, inner_diagonal_conj_eq,
            ← mul_toEuclideanLin_eq' Aᵀ A y, hA, one_toEuclideanLin_apply', Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ c ^ 2 * (spectralNorm Y ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hY_op (sq_nonneg _)
    _ = (c * spectralNorm Y * ‖x‖) ^ 2 := by ring

/-- Every singular value of `H = Fᵀ * Ftilde` lies in `[0, 1]` when `F` and `Ftilde` have
orthonormal columns. -/
theorem svd_singularValue_le_one_of_isOrthonormalCols (hF : F.IsOrthonormalCols)
    (hFt : Ftilde.IsOrthonormalCols) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) (k : Fin r) : |σ_H k| ≤ 1 := by
  classical
  have hspec_diag : spectralNorm (diagonal σ_H) ≤ 1 := by
    rw [show diagonal σ_H = A_Hᵀ * (Fᵀ * Ftilde) * B_H by
      rw [hSVD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAH, Matrix.one_mul, Matrix.mul_assoc, hBH,
        Matrix.mul_one]]
    exact (spectralNorm_transpose_mul_mul_le (isOrthonormalCols_iff.mpr hAH)
      (isOrthonormalCols_iff.mpr hBH) (Fᵀ * Ftilde)).trans <| (spectralNorm_mul_le _ _).trans <|
      (mul_le_mul (by rw [spectralNorm_transpose]; exact hF.spectralNorm_le_one)
        hFt.spectralNorm_le_one (spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hk := (norm_toEuclideanLin_le_spectralNorm (diagonal σ_H) (EuclideanSpace.single k 1)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hspec_diag)
  have hvec : (diagonal σ_H).toEuclideanLin (EuclideanSpace.single k 1) =
      σ_H k • EuclideanSpace.single k (1 : ℝ) := by
    ext i; by_cases hik : i = k <;> simp [toEuclideanLin_coord', Matrix.mulVec_diagonal, hik]
  rw [hvec, norm_smul, Real.norm_eq_abs] at hk; simpa using hk
private lemma svd_sigma_le_one (hF : F.IsOrthonormalCols) (hFt : Ftilde.IsOrthonormalCols)
    (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1) (hσ_nn : ∀ k, 0 ≤ σ_H k)
    (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) (k : Fin r) : σ_H k ≤ 1 :=
  (abs_of_nonneg (hσ_nn k)) ▸ svd_singularValue_le_one_of_isOrthonormalCols hF hFt hAH hBH hSVD k

open scoped Matrix.Norms.Frobenius in
/-- **Procrustes polar approximation error (Frobenius norm)**. -/
theorem frobenius_norm_sub_svdPolar_le_proj [DecidableEq d] (hF : F.IsOrthonormalCols)
    (hFt : Ftilde.IsOrthonormalCols) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k) (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) :
    ‖A_H * B_Hᵀ - Fᵀ * Ftilde‖ ≤ ‖(1 - Ftilde * Ftildeᵀ) * F‖ := by
  simpa only [one_mul] using frobenius_le_mul_of_svd_diag zero_le_one hAH hBH
    (by rw [hSVD]; exact svdPolar_sub_gram hAH) (one_sub_mul_transpose_svd hF hFt hAH hBH hSVD)
    fun k ↦ by have := hσ_nn k; have := svd_sigma_le_one hF hFt hAH hBH hσ_nn hSVD k; nlinarith
/-- **Procrustes polar approximation error (spectral norm)**. -/
theorem spectralNorm_sub_svdPolar_le_proj [DecidableEq d] (hF : F.IsOrthonormalCols)
    (hFt : Ftilde.IsOrthonormalCols) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k) (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) :
    spectralNorm (A_H * B_Hᵀ - Fᵀ * Ftilde) ≤ spectralNorm ((1 - Ftilde * Ftildeᵀ) * F) := by
  simpa only [one_mul] using spectralNorm_le_mul_of_svd_diag zero_le_one hAH hBH
    (by rw [hSVD]; exact svdPolar_sub_gram hAH) (one_sub_mul_transpose_svd hF hFt hAH hBH hSVD)
    fun k ↦ by have := hσ_nn k; have := svd_sigma_le_one hF hFt hAH hBH hσ_nn hSVD k; nlinarith
open scoped Matrix.Norms.Frobenius in
/-- **Procrustes alignment bound from projection residual (Frobenius norm)**. -/
theorem frobenius_norm_sub_mul_svdPolar_le_proj [DecidableEq d] (hF : F.IsOrthonormalCols)
    (hFt : Ftilde.IsOrthonormalCols) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k) (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) :
    ‖Ftilde - F * (A_H * B_Hᵀ)‖ ≤ Real.sqrt 2 * ‖(1 - Ftilde * Ftildeᵀ) * F‖ :=
  frobenius_le_mul_of_svd_diag (Real.sqrt_nonneg _) hAH hBH
    (sub_mul_svdPolar_gram hF hFt hAH hBH hSVD) (one_sub_mul_transpose_svd hF hFt hAH hBH hSVD)
    fun k ↦ by rw [Real.sq_sqrt zero_le_two]; have := hσ_nn k
               have := svd_sigma_le_one hF hFt hAH hBH hσ_nn hSVD k; nlinarith
/-- **Procrustes alignment bound from projection residual (spectral norm)**. -/
theorem spectralNorm_sub_mul_svdPolar_le_proj [DecidableEq d] (hF : F.IsOrthonormalCols)
    (hFt : Ftilde.IsOrthonormalCols) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k) (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) :
    spectralNorm (Ftilde - F * (A_H * B_Hᵀ)) ≤
      Real.sqrt 2 * spectralNorm ((1 - Ftilde * Ftildeᵀ) * F) :=
  spectralNorm_le_mul_of_svd_diag (Real.sqrt_nonneg _) hAH hBH
    (sub_mul_svdPolar_gram hF hFt hAH hBH hSVD) (one_sub_mul_transpose_svd hF hFt hAH hBH hSVD)
    fun k ↦ by rw [Real.sq_sqrt zero_le_two]; have := hσ_nn k
               have := svd_sigma_le_one hF hFt hAH hBH hσ_nn hSVD k; nlinarith
omit [Fintype d] in
private lemma svdPolar_comm_eq {G : Matrix (Fin r) (Fin r) ℝ} (hG : Gᵀ * G = 1) :
    F - Ftilde * Gᵀ = -(Ftilde - F * G) * Gᵀ := by
  rw [Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_assoc, mul_eq_one_comm.mp hG,
    Matrix.mul_one, neg_sub]
open scoped Matrix.Norms.Frobenius in
/-- Reversing the orthogonal polar factor preserves the Frobenius alignment error. -/
theorem frobenius_norm_sub_mul_svdPolar_comm {G : Matrix (Fin r) (Fin r) ℝ} (hG : Gᵀ * G = 1) :
    ‖F - Ftilde * Gᵀ‖ = ‖Ftilde - F * G‖ := by
  rw [svdPolar_comm_eq hG, ← Matrix.frobenius_norm_transpose, transpose_mul, transpose_transpose,
    transpose_neg, (isOrthonormalCols_iff.mpr hG).frobenius_norm_mul_left_eq, norm_neg,
    Matrix.frobenius_norm_transpose]
/-- Reversing the orthogonal polar factor preserves the spectral alignment error. -/
theorem spectralNorm_sub_mul_svdPolar_comm {G : Matrix (Fin r) (Fin r) ℝ} (hG : Gᵀ * G = 1) :
    spectralNorm (F - Ftilde * Gᵀ) = spectralNorm (Ftilde - F * G) := by
  rw [svdPolar_comm_eq hG, (isOrthonormalCols_iff.mpr hG).spectralNorm_mul_transpose_right, neg_sub,
    ← neg_sub Ftilde (F * G), spectralNorm_neg]

end ProcrustesRotation

/-! ### 2. Top-`r` Symmetric Eigenbases and Weyl Orthogonal-Complement Bounds -/

section TopEigenBasis

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Predicate asserting that `F : Matrix d (Fin r) ℝ` is an ordered top-`r` orthonormal
eigenbasis of symmetric `A : Matrix d d ℝ` with eigenvalues `dA` matching `hA.eigenvalues₀`. -/
def IsTopEigenBasis (A : Matrix d d ℝ) (r : ℕ) (F : Matrix d (Fin r) ℝ) (dA : Fin r → ℝ) : Prop :=
  ∃ hA : A.IsHermitian, F.IsOrthonormalCols ∧ A * F = F * diagonal dA ∧ Antitone dA ∧
    ∀ (k : Fin r) (hk : (k : ℕ) < Fintype.card d), dA k = hA.eigenvalues₀ ⟨k, hk⟩
theorem isTopEigenBasis_def (A : Matrix d d ℝ) (r : ℕ) (F : Matrix d (Fin r) ℝ) (dA : Fin r → ℝ) :
    IsTopEigenBasis A r F dA ↔ ∃ hA : A.IsHermitian, F.IsOrthonormalCols ∧
      A * F = F * diagonal dA ∧ Antitone dA ∧
      ∀ (k : Fin r) (hk : (k : ℕ) < Fintype.card d), dA k = hA.eigenvalues₀ ⟨k, hk⟩ := by rfl
theorem isTopEigenBasis_iff (A : Matrix d d ℝ) (r : ℕ) (F : Matrix d (Fin r) ℝ) (dA : Fin r → ℝ) :
    IsTopEigenBasis A r F dA ↔ Aᵀ = A ∧ F.IsOrthonormalCols ∧ A * F = F * diagonal dA ∧
      Antitone dA ∧ ∀ (hA : A.IsHermitian) (k : Fin r) (hk : (k : ℕ) < Fintype.card d),
        dA k = hA.eigenvalues₀ ⟨k, hk⟩ :=
  ⟨fun ⟨hA, hF, hAF, hanti, heig⟩ ↦ ⟨transpose_eq_of_isHermitian hA, hF, hAF, hanti, fun _ ↦ heig⟩,
   fun ⟨hA, hF, hAF, hanti, heig⟩ ↦
      ⟨isHermitian_of_transpose_eq hA, hF, hAF, hanti, heig (isHermitian_of_transpose_eq hA)⟩⟩
namespace IsTopEigenBasis
variable {A : Matrix d d ℝ} {r : ℕ} {F : Matrix d (Fin r) ℝ} {dA : Fin r → ℝ}
theorem isHermitian (h : IsTopEigenBasis A r F dA) : A.IsHermitian := h.1
theorem isSymm (h : IsTopEigenBasis A r F dA) : Aᵀ = A := transpose_eq_of_isHermitian h.1
theorem isOrthonormalCols (h : IsTopEigenBasis A r F dA) : F.IsOrthonormalCols := h.2.1
theorem mul_eq (h : IsTopEigenBasis A r F dA) : A * F = F * diagonal dA := h.2.2.1
theorem antitone (h : IsTopEigenBasis A r F dA) : Antitone dA := h.2.2.2.1
theorem eigenvalues₀_eq (h : IsTopEigenBasis A r F dA) (hA : A.IsHermitian) (k : Fin r)
    (hk : (k : ℕ) < Fintype.card d) : dA k = hA.eigenvalues₀ ⟨k, hk⟩ := h.2.2.2.2 k hk
end IsTopEigenBasis

omit [DecidableEq d] in
private lemma orthogonal_range_eq_bot_of_card_eq {r : ℕ} {F : Matrix d (Fin r) ℝ}
    (hF : F.IsOrthonormalCols) (hcard : Fintype.card d = r) :
    (LinearMap.range F.toEuclideanLin)ᗮ = ⊥ := by
  have htop : LinearMap.range F.toEuclideanLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hF.rank_eq_card, Fintype.card_fin,
        finrank_euclideanSpace, hcard])
  rw [htop, Submodule.top_orthogonal_eq_bot]

/-- **Eigenvalue cutoff from orthogonal-complement quadratic form**. -/
theorem eigenvalues₀_le_of_mem_orthogonal {A : Matrix d d ℝ} (hA : A.IsHermitian) {r : ℕ}
    (hr : r < Fintype.card d) {F : Matrix d (Fin r) ℝ} (hF : F.IsOrthonormalCols) {lamNext : ℝ}
    (hup : ∀ y ∈ (LinearMap.range F.toEuclideanLin)ᗮ,
      ⟪y, A.toEuclideanLin y⟫_ℝ ≤ lamNext * ‖y‖ ^ 2) : hA.eigenvalues₀ ⟨r, hr⟩ ≤ lamNext := by
  obtain ⟨V, hVdim, hVlow⟩ := (isSymmetric_toEuclideanLin_iff.mpr
    hA).exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace ⟨r, hr⟩
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ d) <
      Module.finrank ℝ (LinearMap.range F.toEuclideanLin)ᗮ + Module.finrank ℝ V := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range F.toEuclideanLin)
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hF.rank_eq_card, Fintype.card_fin,
      finrank_euclideanSpace] at h1
    have hVdim' : Module.finrank ℝ V = r + 1 := hVdim
    rw [finrank_euclideanSpace]; omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.inf_ne_bot_of_finrank_lt hcard)
  obtain ⟨hzU, hzV⟩ := Submodule.mem_inf.mp hz
  have hy1 : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have h2 := hup (‖z‖⁻¹ • z) ((LinearMap.range F.toEuclideanLin)ᗮ.smul_mem _ hzU)
  rw [real_inner_comm, hy1, one_pow, mul_one] at h2
  exact (hVlow (‖z‖⁻¹ • z) (V.smul_mem _ hzV) hy1).trans h2

/-- If `F : Matrix d (Fin r) ℝ` has orthonormal columns and `A * F = F * diagonal dA` with `dA`
matching the top `r` eigenvalues of `A`, then on `(range F)ᗮ` the quadratic form of `A` is at most
`hA.eigenvalues₀ ⟨r, hr⟩` whenever `r < Fintype.card d`. -/
theorem inner_toEuclideanLin_le_eigenvalues₀_of_mem_orthogonal_of_eigenbasis
    {A : Matrix d d ℝ} (hA : A.IsHermitian) {r : ℕ} (hr : r < Fintype.card d)
    {F : Matrix d (Fin r) ℝ} (hF : F.IsOrthonormalCols) {dA : Fin r → ℝ}
    (hAF : A * F = F * diagonal dA)
    (heig : ∀ k : Fin r, dA k = hA.eigenvalues₀ ⟨k, lt_trans k.isLt hr⟩)
    {y : EuclideanSpace ℝ d} (hy : y ∈ (LinearMap.range F.toEuclideanLin)ᗮ) :
    ⟪y, A.toEuclideanLin y⟫_ℝ ≤ hA.eigenvalues₀ ⟨r, hr⟩ * ‖y‖ ^ 2 := by
  classical by_contra! hgt
  have hy0 : y ≠ 0 := by rintro rfl; simp at hgt
  let lamR := hA.eigenvalues₀ ⟨r, hr⟩; let w : EuclideanSpace ℝ d := ‖y‖⁻¹ • y
  have hw1 : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  have hw_gt : lamR < ⟪w, A.toEuclideanLin w⟫_ℝ := by
    change lamR < ⟪‖y‖⁻¹ • y, A.toEuclideanLin (‖y‖⁻¹ • y)⟫_ℝ
    rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, ← mul_assoc,
      ← sq, inv_pow, ← div_eq_inv_mul]
    exact (lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hy0))).mpr hgt
  let S : Finset (Fin r) := Finset.univ.filter fun k : Fin r ↦ lamR < dA k; let p : ℕ := S.card
  have hp_le : p ≤ r := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin r)
  have hAp_le : hA.eigenvalues₀ ⟨p, lt_of_le_of_lt hp_le hr⟩ ≤ lamR := by
    by_contra! hlt
    rcases eq_or_lt_of_le hp_le with hp_eq | hpr
    · exact lt_irrefl _ (by convert hlt using 2; exact Fin.ext hp_eq.symm)
    · have hsub : (Finset.univ.filter fun k : Fin r ↦ (k : ℕ) ≤ p) ⊆ S := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hk ⊢; rw [heig k]
        exact hlt.trans_le (hA.eigenvalues₀_antitone
          (show (⟨k.val, lt_trans k.isLt hr⟩ : Fin (Fintype.card d)) ≤
              ⟨p, lt_of_le_of_lt hp_le hr⟩ from
            hk))
      have hs : (Finset.univ.filter fun k : Fin r ↦ (k : ℕ) ≤ p) =
          Finset.univ.filter fun k : Fin r ↦ (k : ℕ) < p + 1 := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
      have hcard := Finset.card_le_card hsub
      rw [hs, Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_of_lt hpr)] at hcard; omega
  let q : Fin r → EuclideanSpace ℝ d := fun k ↦ F.toEuclideanLin (EuclideanSpace.single k 1)
  let v : S ⊕ Unit → EuclideanSpace ℝ d := Sum.elim (fun k ↦ q k.val) (fun _ ↦ w)
  have hqw : ∀ k, ⟪q k, w⟫_ℝ = 0 := fun k ↦ Submodule.inner_right_of_mem_orthogonal
    (LinearMap.mem_range.mpr ⟨EuclideanSpace.single k 1, rfl⟩)
    ((LinearMap.range F.toEuclideanLin)ᗮ.smul_mem _ hy)
  have hqq : ∀ k₁ k₂, ⟪q k₁, q k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 := fun k₁ k₂ ↦ by
    change ⟪hF.toLinearIsometry _, hF.toLinearIsometry _⟫_ℝ = _
    rw [hF.toLinearIsometry.inner_map_map, EuclideanSpace.inner_single_left]
    by_cases h : k₁ = k₂ <;> simp [h]
  have hv_ortho : Orthonormal ℝ v := orthonormal_iff_ite.mpr <| by
    rintro (k₁ | _) (k₂ | _)
    · by_cases h : k₁ = k₂
      · subst h; simp only [v, Sum.elim_inl, ↓reduceIte, hqq]
      · simp only [v, Sum.elim_inl, Sum.inl.injEq, h, ↓reduceIte, hqq, Subtype.coe_inj]
    · simpa [v] using hqw k₁.val
    · simpa [v, real_inner_comm] using hqw k₂.val
    · simp [v, hw1]
  let hAsym := isSymmetric_toEuclideanLin_iff.mpr hA
  obtain ⟨x, hxV₀, hx1, hx_le⟩ := hAsym.exists_unit_vector_re_inner_le_eigenvalue
    finrank_euclideanSpace ⟨p, lt_of_le_of_lt hp_le hr⟩ (Submodule.span ℝ (Set.range v))
    (by rw [finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_unit])
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxV₀
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hc; subst hc
  let μ : S ⊕ Unit → ℝ := Sum.elim (fun k ↦ dA k.val) (fun _ ↦ ⟪w, A.toEuclideanLin w⟫_ℝ)
  have hAq : ∀ k, A.toEuclideanLin (q k) = dA k • q k := fun k ↦ by
    rw [show q k = F.toEuclideanLin (EuclideanSpace.single k 1) from rfl, ← mul_toEuclideanLin_eq',
      hAF, mul_toEuclideanLin_eq', show (diagonal dA).toEuclideanLin (EuclideanSpace.single k 1) =
        dA k • EuclideanSpace.single k 1 by
        ext j; by_cases hjk : j = k <;> simp [toEuclideanLin_coord', Matrix.mulVec_diagonal, hjk],
      map_smul]
  have hinner_A : ∀ i j, ⟪v i, A.toEuclideanLin (v j)⟫_ℝ = if i = j then μ i else 0 := by
    rintro (k₁ | _) (k₂ | _)
    · by_cases h : k₁ = k₂
      · subst h; simp only [v, μ, Sum.elim_inl, ↓reduceIte, hAq, inner_smul_right, hqq, mul_one]
      · simp only [v, Sum.elim_inl, Sum.inl.injEq, h, ↓reduceIte, hAq, inner_smul_right, hqq,
        Subtype.coe_inj, mul_zero]
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      rw [← hAsym (q k₁.val) w, hAq, inner_smul_left, starRingEnd_apply, star_trivial, hqw,
          mul_zero]
    · simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte, hAq, inner_smul_right]
      rw [real_inner_comm, hqw, mul_zero]
    · simp only [v, μ, Sum.elim_inr, ↓reduceIte]
  have hnorm_sum : ∑ i : S ⊕ Unit, c i ^ 2 = 1 := by
    simpa only [real_inner_self_eq_norm_sq, hx1, one_pow, inner_sum, sum_inner, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, orthonormal_iff_ite.mp hv_ortho, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← sq] using
      (show ⟪∑ i, c i • v i, ∑ j, c j • v j⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq, hx1, one_pow])
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : S ⊕ Unit, 0 < c i₀ ^ 2 := by
    by_contra! hle; linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hle i]
  have hμ_gt : ∀ i, lamR < μ i := by
    rintro (k | _)
    · exact (Finset.mem_filter.mp k.property).2
    · exact hw_gt
  have hstrict : lamR < ∑ i : S ⊕ Unit, μ i * c i ^ 2 := by
    rw [show lamR = ∑ i : S ⊕ Unit, lamR * c i ^ 2 by rw [← Finset.mul_sum, hnorm_sum, mul_one]]
    exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hμ_gt i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (hμ_gt i₀) hi₀⟩
  have hquad_sum : ⟪∑ i, c i • v i, A.toEuclideanLin (∑ j, c j • v j)⟫_ℝ =
      ∑ i : S ⊕ Unit, μ i * c i ^ 2 := by
    simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hinner_A, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [RCLike.re_to_real, real_inner_comm] at hx_le
  change ⟪∑ i, c i • v i, A.toEuclideanLin (∑ j, c j • v j)⟫_ℝ ≤
    hA.eigenvalues₀ ⟨p, lt_of_le_of_lt hp_le hr⟩ at hx_le
  linarith

/-- On `(LinearMap.range F.toEuclideanLin)ᗮ`, a top-`r` eigenbasis of `A` satisfies
`⟪y, A y⟫ ≤ hA.eigenvalues₀ ⟨r, hr⟩ * ‖y‖ ^ 2`. -/
theorem IsTopEigenBasis.inner_toEuclideanLin_le_eigenvalues₀_of_mem_orthogonal
    {A : Matrix d d ℝ} {r : ℕ} (hr : r < Fintype.card d) {F : Matrix d (Fin r) ℝ}
    {dA : Fin r → ℝ} (h : IsTopEigenBasis A r F dA) {y : EuclideanSpace ℝ d}
    (hy : y ∈ (LinearMap.range F.toEuclideanLin)ᗮ) :
    ⟪y, A.toEuclideanLin y⟫_ℝ ≤ h.isHermitian.eigenvalues₀ ⟨r, hr⟩ * ‖y‖ ^ 2 :=
  inner_toEuclideanLin_le_eigenvalues₀_of_mem_orthogonal_of_eigenbasis h.isHermitian hr
    h.isOrthonormalCols h.mul_eq (fun k ↦ h.eigenvalues₀_eq h.isHermitian k _) hy

/-- **Automatic Weyl orthogonal-complement bound**. -/
theorem IsTopEigenBasis.inner_toEuclideanLin_add_le_of_mem_orthogonal
    {A W : Matrix d d ℝ} (hA : A.IsHermitian) {r : ℕ} {F Ftilde : Matrix d (Fin r) ℝ}
    (hF : F.IsOrthonormalCols) {dAtilde : Fin r → ℝ} {lamNext : ℝ}
    (hup : ∀ y ∈ (LinearMap.range F.toEuclideanLin)ᗮ, ⟪y, A.toEuclideanLin y⟫_ℝ ≤ lamNext * ‖y‖ ^ 2)
    (hFt_top : IsTopEigenBasis (A + W) r Ftilde dAtilde) {y : EuclideanSpace ℝ d}
    (hy : y ∈ (LinearMap.range Ftilde.toEuclideanLin)ᗮ) :
    ⟪y, (A + W).toEuclideanLin y⟫_ℝ ≤ (lamNext + spectralNorm W) * ‖y‖ ^ 2 := by
  rcases eq_or_lt_of_le hFt_top.isOrthonormalCols.card_le with hfull | hlt
  · rw [Fintype.card_fin] at hfull
    rw [orthogonal_range_eq_bot_of_card_eq hFt_top.isOrthonormalCols hfull.symm,
      Submodule.mem_bot] at hy; subst hy; simp
  · rw [Fintype.card_fin] at hlt
    have hA_eig := eigenvalues₀_le_of_mem_orthogonal hA hlt hF hup
    open scoped Matrix.Norms.L2Operator in
    have hw := (abs_sub_le_iff.mp (hFt_top.isHermitian.abs_eigenvalues₀_sub_le_norm hA ⟨r, hlt⟩)).1
    rw [add_sub_cancel_left, ← spectralNorm_eq_l2OpNorm] at hw
    exact (hFt_top.inner_toEuclideanLin_le_eigenvalues₀_of_mem_orthogonal hlt hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end TopEigenBasis

/-! ### 3. Symmetric Procrustes Subspace Perturbation and Commutator Bounds -/

section SymmetricProcrustes

variable {d : Type*} [Fintype d] [DecidableEq d] {r : ℕ}
  {A W : Matrix d d ℝ} {F Ftilde : Matrix d (Fin r) ℝ} {dA dAtilde : Fin r → ℝ}
  {lamR lamNext : ℝ} {A_H B_H : Matrix (Fin r) (Fin r) ℝ} {σ_H : Fin r → ℝ}

private lemma lin_sylvester_proj_seminorm_le {E F_sp : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F_sp] [InnerProductSpace ℝ F_sp] [FiniteDimensional ℝ F_sp]
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ F_sp E)
    {A_lin : E →ₗ[ℝ] E} {M_lin : F_sp →ₗ[ℝ] F_sp} {U : Submodule ℝ E}
    (hAsym : A_lin.IsSymmetric) (hMsym : M_lin.IsSymmetric)
    (hU_inv : ∀ x ∈ U, A_lin x ∈ U) {a c : ℝ}
    (hlow_spec : Module.End.PointSpectrumIn M_lin ⊤ (Set.Ici a))
    (hup_in : ∀ y ∈ Uᗮ, ⟪y, A_lin y⟫_ℝ ≤ c * ‖y‖ ^ 2)
    (X_lin : F_sp →ₗ[ℝ] E) {P_lin R_lin : F_sp →ₗ[ℝ] E}
    (hP : ∀ x, P_lin x = Uᗮ.starProjection (X_lin x))
    (hR : ∀ x, R_lin x = A_lin (X_lin x) - X_lin (M_lin x)) :
    (a - c) * N P_lin ≤ N R_lin := by
  let A_clm := LinearMap.toContinuousLinearMap A_lin
  let M_clm := LinearMap.toContinuousLinearMap M_lin
  let X_clm := LinearMap.toContinuousLinearMap X_lin
  have hP_eq : P_lin = (Uᗮ.starProjection ∘L X_clm).toLinearMap :=
    LinearMap.ext fun x ↦ hP x
  have hR_eq : R_lin = (A_clm.sylvester M_clm X_clm).toLinearMap := LinearMap.ext fun x ↦ by
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.sylvester_apply, sub_apply,
      ContinuousLinearMap.comp_apply]
    exact hR x
  rw [hP_eq, hR_eq]
  exact N.mul_map_starProjection_comp_le_map_sylvester_apply hAsym hMsym hU_inv
    (a := a) (b := max a ‖M_clm‖) (δ := a - c)
    ⟨Module.End.pointSpectrumIn_iff.mpr fun x hx hx0 μ hμ ↦
      ⟨Module.End.pointSpectrumIn_iff.mp hlow_spec x hx hx0 μ hμ,
      (le_abs_self μ).trans <| (ContinuousLinearMap.abs_le_norm_of_mem_restrictedPointSpectrum
        (Module.End.mem_restrictedPointSpectrum (A := M_clm.toLinearMap) Submodule.mem_top hx0
          hμ)).trans (le_max_right _ _)⟩,
      (Module.End.pointSpectrumIn_Iic_of_re_inner_apply_self_le fun y hy ↦ by
        change ⟪A_lin y, y⟫_ℝ ≤ c * ‖y‖ ^ 2
        rw [real_inner_comm]; exact hup_in y hy).mono le_rfl fun ν hν ↦ by
        simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
        intro hlt; linarith [Set.mem_Iic.mp hν]⟩ X_clm
private lemma sylvester_proj_seminorm_le
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin r)) (EuclideanSpace ℝ d))
    (hAtilde : (A + W)ᵀ = A + W) (hFt : Ftilde.IsOrthonormalCols) (hAF : A * F = F * diagonal dA)
    (hAtFt : (A + W) * Ftilde = Ftilde * diagonal dAtilde) (hlow : ∀ k : Fin r, lamR ≤ dA k)
    (hup : ∀ y ∈ (LinearMap.range Ftilde.toEuclideanLin)ᗮ,
      ⟪y, (A + W).toEuclideanLin y⟫_ℝ ≤ (lamNext + spectralNorm W) * ‖y‖ ^ 2) :
    (lamR - lamNext - spectralNorm W) * N (((1 - Ftilde * Ftildeᵀ) * F).toEuclideanLin) ≤
      N ((W * F).toEuclideanLin) := by
  have hU_inv : ∀ x ∈ LinearMap.range Ftilde.toEuclideanLin,
      (A + W).toEuclideanLin x ∈ LinearMap.range Ftilde.toEuclideanLin := by
    rintro _ ⟨v, rfl⟩; refine ⟨(diagonal dAtilde).toEuclideanLin v, ?_⟩
    rw [← mul_toEuclideanLin_eq', ← hAtFt, mul_toEuclideanLin_eq']
  have hlow_spec : Module.End.PointSpectrumIn (diagonal dA).toEuclideanLin ⊤ (Set.Ici lamR) :=
    Module.End.pointSpectrumIn_iff.mpr fun x _ hx0 μ hx ↦ by
      obtain ⟨k, hk⟩ : ∃ k : Fin r, x.ofLp k ≠ 0 := by
        by_contra! hzero; exact hx0 (PiLp.ext fun k ↦ hzero k)
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp k) hx
      rw [toEuclideanLin_coord', Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul] at hcoord
      have heq : dA k = μ := mul_right_cancel₀ hk hcoord
      exact Set.mem_Ici.mpr (heq ▸ hlow k)
  rw [show lamR - lamNext - spectralNorm W = lamR - (lamNext + spectralNorm W) by ring]
  exact lin_sylvester_proj_seminorm_le N
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_of_transpose_eq hAtilde))
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_of_transpose_eq (diagonal_transpose dA)))
    hU_inv hlow_spec hup F.toEuclideanLin
    (fun x ↦ by
      rw [mul_toEuclideanLin_eq', ← hFt.toEuclideanLin_one_sub_mul_transpose_eq_starProjection]
      rfl)
    (fun x ↦ by
      rw [← mul_toEuclideanLin_eq', ← mul_toEuclideanLin_eq', ← hAF,
        ← LinearMap.sub_apply, ← map_sub]
      congr 1; rw [Matrix.add_mul, add_sub_cancel_left])
open scoped Matrix.Norms.Frobenius in
/-- **Factor-1 Davis–Kahan residual projection bound (Frobenius norm)**. -/
theorem sylvester_proj_frobenius_le (hAtilde : (A + W)ᵀ = A + W) (hFt : Ftilde.IsOrthonormalCols)
    (hAF : A * F = F * diagonal dA) (hAtFt : (A + W) * Ftilde = Ftilde * diagonal dAtilde)
    (hlow : ∀ k : Fin r, lamR ≤ dA k) (hup : ∀ y ∈ (LinearMap.range Ftilde.toEuclideanLin)ᗮ,
      ⟪y, (A + W).toEuclideanLin y⟫_ℝ ≤ (lamNext + spectralNorm W) * ‖y‖ ^ 2) :
    (lamR - lamNext - spectralNorm W) * ‖(1 - Ftilde * Ftildeᵀ) * F‖ ≤ ‖W * F‖ := by
  simpa only [← frobenius_norm_eq_tauCeti_frobenius] using sylvester_proj_seminorm_le
    (TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ _ _) hAtilde hFt hAF hAtFt hlow hup
/-- **Factor-1 Davis–Kahan residual projection bound (spectral norm)**. -/
theorem sylvester_proj_spectralNorm_le (hAtilde : (A + W)ᵀ = A + W) (hFt : Ftilde.IsOrthonormalCols)
    (hAF : A * F = F * diagonal dA) (hAtFt : (A + W) * Ftilde = Ftilde * diagonal dAtilde)
    (hlow : ∀ k : Fin r, lamR ≤ dA k) (hup : ∀ y ∈ (LinearMap.range Ftilde.toEuclideanLin)ᗮ,
      ⟪y, (A + W).toEuclideanLin y⟫_ℝ ≤ (lamNext + spectralNorm W) * ‖y‖ ^ 2) :
    (lamR - lamNext - spectralNorm W) * spectralNorm ((1 - Ftilde * Ftildeᵀ) * F) ≤
      spectralNorm (W * F) := by
  simpa only [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply, ← spectralNorm_def] using
    sylvester_proj_seminorm_le (TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ _ _)
      hAtilde hFt hAF hAtFt hlow hup
private lemma procrustes_div_combine {x p w den : ℝ} (hden : 0 < den)
    (h1 : x ≤ Real.sqrt 2 * p) (h2 : den * p ≤ w) : x ≤ Real.sqrt 2 * w / den := by
  rw [le_div_iff₀ hden, mul_comm x]; exact (mul_le_mul_of_nonneg_left h1 hden.le).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
open scoped Matrix.Norms.Frobenius in
/-- **Symmetric eigenspace Procrustes perturbation (Frobenius norm)**. -/
theorem symmetric_procrustes_frobenius_le (hAtilde : (A + W)ᵀ = A + W) (hF : F.IsOrthonormalCols)
    (hFt : Ftilde.IsOrthonormalCols) (hAF : A * F = F * diagonal dA)
    (hAtFt : (A + W) * Ftilde = Ftilde * diagonal dAtilde) (hlow : ∀ k : Fin r, lamR ≤ dA k)
    (hup : ∀ y ∈ (LinearMap.range Ftilde.toEuclideanLin)ᗮ,
      ⟪y, (A + W).toEuclideanLin y⟫_ℝ ≤ (lamNext + spectralNorm W) * ‖y‖ ^ 2)
    (hgap : spectralNorm W < lamR - lamNext) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k) (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) :
    ‖Ftilde - F * (A_H * B_Hᵀ)‖ ≤ Real.sqrt 2 * ‖W * F‖ / ((lamR - lamNext) - spectralNorm W) :=
  procrustes_div_combine (sub_pos.mpr hgap)
    (frobenius_norm_sub_mul_svdPolar_le_proj hF hFt hAH hBH hσ_nn hSVD)
    (sylvester_proj_frobenius_le hAtilde hFt hAF hAtFt hlow hup)
/-- **Symmetric eigenspace Procrustes perturbation (spectral norm)**. -/
theorem symmetric_procrustes_spectralNorm_le (hAtilde : (A + W)ᵀ = A + W) (hF : F.IsOrthonormalCols)
    (hFt : Ftilde.IsOrthonormalCols) (hAF : A * F = F * diagonal dA)
    (hAtFt : (A + W) * Ftilde = Ftilde * diagonal dAtilde) (hlow : ∀ k : Fin r, lamR ≤ dA k)
    (hup : ∀ y ∈ (LinearMap.range Ftilde.toEuclideanLin)ᗮ,
      ⟪y, (A + W).toEuclideanLin y⟫_ℝ ≤ (lamNext + spectralNorm W) * ‖y‖ ^ 2)
    (hgap : spectralNorm W < lamR - lamNext) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k) (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) :
    spectralNorm (Ftilde - F * (A_H * B_Hᵀ)) ≤
      Real.sqrt 2 * spectralNorm (W * F) / ((lamR - lamNext) - spectralNorm W) :=
  procrustes_div_combine (sub_pos.mpr hgap)
    (spectralNorm_sub_mul_svdPolar_le_proj hF hFt hAH hBH hσ_nn hSVD)
    (sylvester_proj_spectralNorm_le hAtilde hFt hAF hAtFt hlow hup)
open scoped Matrix.Norms.Frobenius in
/-- **Symmetric Procrustes perturbation via Weyl** (Frobenius norm). -/
theorem IsTopEigenBasis.symmetric_procrustes_frobenius_le (hA : Aᵀ = A) (hF : F.IsOrthonormalCols)
    (hAF : A * F = F * diagonal dA) (hFt_top : IsTopEigenBasis (A + W) r Ftilde dAtilde)
    (hlow : ∀ k : Fin r, lamR ≤ dA k)
    (hup : ∀ y ∈ (LinearMap.range F.toEuclideanLin)ᗮ, ⟪y, A.toEuclideanLin y⟫_ℝ ≤ lamNext * ‖y‖ ^ 2)
    (hgap : spectralNorm W < lamR - lamNext) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k) (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) :
    ‖Ftilde - F * (A_H * B_Hᵀ)‖ ≤ Real.sqrt 2 * ‖W * F‖ / ((lamR - lamNext) - spectralNorm W) :=
  Matrix.symmetric_procrustes_frobenius_le hFt_top.isSymm hF hFt_top.isOrthonormalCols hAF
    hFt_top.mul_eq hlow (fun _ hy ↦ hFt_top.inner_toEuclideanLin_add_le_of_mem_orthogonal
      (isHermitian_of_transpose_eq hA) hF hup hy) hgap hAH hBH hσ_nn hSVD
/-- **Symmetric Procrustes perturbation via Weyl** (spectral norm). -/
theorem IsTopEigenBasis.symmetric_procrustes_spectralNorm_le (hA : Aᵀ = A)
    (hF : F.IsOrthonormalCols) (hAF : A * F = F * diagonal dA)
    (hFt_top : IsTopEigenBasis (A + W) r Ftilde dAtilde) (hlow : ∀ k : Fin r, lamR ≤ dA k)
    (hup : ∀ y ∈ (LinearMap.range F.toEuclideanLin)ᗮ, ⟪y, A.toEuclideanLin y⟫_ℝ ≤ lamNext * ‖y‖ ^ 2)
    (hgap : spectralNorm W < lamR - lamNext) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k) (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) :
    spectralNorm (Ftilde - F * (A_H * B_Hᵀ)) ≤
      Real.sqrt 2 * spectralNorm (W * F) / ((lamR - lamNext) - spectralNorm W) :=
  Matrix.symmetric_procrustes_spectralNorm_le hFt_top.isSymm hF hFt_top.isOrthonormalCols hAF
    hFt_top.mul_eq hlow (fun _ hy ↦ hFt_top.inner_toEuclideanLin_add_le_of_mem_orthogonal
      (isHermitian_of_transpose_eq hA) hF hup hy) hgap hAH hBH hσ_nn hSVD
omit [DecidableEq d] in
private lemma eigen_procrustes_commutator_identity (hA : Aᵀ = A) (hAtilde : (A + W)ᵀ = A + W)
    (hAF : A * F = F * diagonal dA) (hAtFt : (A + W) * Ftilde = Ftilde * diagonal dAtilde)
    (G : Matrix (Fin r) (Fin r) ℝ) :
    diagonal dA * G - G * diagonal dAtilde =
      diagonal dA * (G - Fᵀ * Ftilde) - (W * F)ᵀ * Ftilde -
        (G - Fᵀ * Ftilde) * diagonal dAtilde := by
  have hW : Wᵀ = W := by
    simpa only [add_sub_cancel_left] using (show (A + W - A)ᵀ = A + W - A by
      rw [transpose_sub, hAtilde, hA])
  have hFT_A : Fᵀ * A = diagonal dA * Fᵀ := by
    simpa only [transpose_mul, hA, diagonal_transpose] using congrArg transpose hAF
  have hH_comm : diagonal dA * (Fᵀ * Ftilde) - (Fᵀ * Ftilde) * diagonal dAtilde =
      -((W * F)ᵀ * Ftilde) := by
    calc diagonal dA * (Fᵀ * Ftilde) - (Fᵀ * Ftilde) * diagonal dAtilde
        = (diagonal dA * Fᵀ) * Ftilde - Fᵀ * (Ftilde * diagonal dAtilde) := by
            simp [Matrix.mul_assoc]
      _ = Fᵀ * A * Ftilde - Fᵀ * ((A + W) * Ftilde) := by rw [hFT_A, hAtFt]
      _ = -(Fᵀ * W * Ftilde) := by
            rw [Matrix.add_mul, Matrix.mul_add]; simp [Matrix.mul_assoc]
      _ = -((W * F)ᵀ * Ftilde) := by rw [transpose_mul, hW, Matrix.mul_assoc]
  rw [show diagonal dA * G - G * diagonal dAtilde = diagonal dA * (G - Fᵀ * Ftilde) +
    (diagonal dA * (Fᵀ * Ftilde) - (Fᵀ * Ftilde) * diagonal dAtilde) -
    (G - Fᵀ * Ftilde) * diagonal dAtilde by rw [Matrix.mul_sub, Matrix.sub_mul]; abel, hH_comm]
  abel
private lemma spectralNorm_diagonal_le_of_mul_eq (hF : F.IsOrthonormalCols)
    (hAF : A * F = F * diagonal dA) {c : ℝ} (hAc : spectralNorm A ≤ c) :
    spectralNorm (diagonal dA) ≤ c := by
  rw [show diagonal dA = Fᵀ * A * F by
    rw [Matrix.mul_assoc, hAF, ← Matrix.mul_assoc, isOrthonormalCols_iff.mp hF, Matrix.one_mul]]
  exact (spectralNorm_transpose_mul_mul_le hF hF A).trans hAc
private lemma symmetric_commutator_abstract (hA : Aᵀ = A) (hAtilde : (A + W)ᵀ = A + W)
    (hF : F.IsOrthonormalCols) (hFt : Ftilde.IsOrthonormalCols) (hAF : A * F = F * diagonal dA)
    (hAtFt : (A + W) * Ftilde = Ftilde * diagonal dAtilde) {lam1 : ℝ}
    (hA_norm : spectralNorm A ≤ lam1) (hgap : spectralNorm W < lamR - lamNext)
    {G : Matrix (Fin r) (Fin r) ℝ} {N_rr : Matrix (Fin r) (Fin r) ℝ → ℝ}
    {N_dr : Matrix d (Fin r) ℝ → ℝ} {N_rd : Matrix (Fin r) d ℝ → ℝ}
    (hsub : ∀ X Y : Matrix (Fin r) (Fin r) ℝ, N_rr (X - Y) ≤ N_rr X + N_rr Y)
    (hmulL : ∀ X Y : Matrix (Fin r) (Fin r) ℝ, N_rr (X * Y) ≤ spectralNorm X * N_rr Y)
    (hmulR : ∀ X Y : Matrix (Fin r) (Fin r) ℝ, N_rr (X * Y) ≤ N_rr X * spectralNorm Y)
    (hmulRD : ∀ (X : Matrix (Fin r) d ℝ) (Y : Matrix d (Fin r) ℝ),
      N_rr (X * Y) ≤ N_rd X * spectralNorm Y)
    (htrans : ∀ X : Matrix d (Fin r) ℝ, N_rd Xᵀ = N_dr X)
    (hnn : ∀ X : Matrix (Fin r) (Fin r) ℝ, 0 ≤ N_rr X)
    (hnnRD : ∀ X : Matrix (Fin r) d ℝ, 0 ≤ N_rd X)
    (hGH : N_rr (G - Fᵀ * Ftilde) ≤ N_dr (W * F) / (lamR - lamNext - spectralNorm W)) :
    N_rr (diagonal dA * G - G * diagonal dAtilde) ≤
      ((2 * lam1 + spectralNorm W) / ((lamR - lamNext) - spectralNorm W) + 1) * N_dr (W * F) := by
  have hden := sub_pos.mpr hgap
  have hdA := spectralNorm_diagonal_le_of_mul_eq hF hAF hA_norm
  have hdAt := spectralNorm_diagonal_le_of_mul_eq hFt hAtFt
    ((spectralNorm_add_le A W).trans (add_le_add hA_norm le_rfl))
  rw [eigen_procrustes_commutator_identity hA hAtilde hAF hAtFt G]
  refine ((hsub _ _).trans (add_le_add (hsub _ _) le_rfl) |>.trans (add_le_add (add_le_add
    ((hmulL _ _).trans (mul_le_mul hdA hGH (hnn _) ((spectralNorm_nonneg A).trans hA_norm)))
    ((hmulRD _ _).trans <|
      (mul_le_of_le_one_right (hnnRD _) hFt.spectralNorm_le_one).trans_eq (htrans _)))
    ((hmulR _ _).trans (mul_le_mul hGH hdAt (spectralNorm_nonneg _)
      (div_nonneg (htrans (W * F) ▸ hnnRD _) hden.le))))).trans_eq (by ring)
open scoped Matrix.Norms.Frobenius in
/-- **Symmetric eigenvalue Procrustes commutator bound (Frobenius norm)**. -/
theorem symmetric_eigen_procrustes_commutator_frobenius_le (hA : Aᵀ = A)
    (hAtilde : (A + W)ᵀ = A + W) (hF : F.IsOrthonormalCols) (hFt : Ftilde.IsOrthonormalCols)
    (hAF : A * F = F * diagonal dA) (hAtFt : (A + W) * Ftilde = Ftilde * diagonal dAtilde)
    {lam1 : ℝ} (hA_norm : spectralNorm A ≤ lam1) (hlow : ∀ k : Fin r, lamR ≤ dA k)
    (hup : ∀ y ∈ (LinearMap.range Ftilde.toEuclideanLin)ᗮ,
      ⟪y, (A + W).toEuclideanLin y⟫_ℝ ≤ (lamNext + spectralNorm W) * ‖y‖ ^ 2)
    (hgap : spectralNorm W < lamR - lamNext) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k) (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) :
    ‖diagonal dA * (A_H * B_Hᵀ) - (A_H * B_Hᵀ) * diagonal dAtilde‖ ≤
      ((2 * lam1 + spectralNorm W) / ((lamR - lamNext) - spectralNorm W) + 1) * ‖W * F‖ :=
  symmetric_commutator_abstract hA hAtilde hF hFt hAF hAtFt hA_norm hgap norm_sub_le
    frobenius_norm_mul_le_spectralNorm_mul frobenius_norm_mul_le_mul_spectralNorm
    frobenius_norm_mul_le_mul_spectralNorm Matrix.frobenius_norm_transpose norm_nonneg norm_nonneg
    (by have hden := sub_pos.mpr hgap; rw [le_div_iff₀ hden, mul_comm]
        exact (mul_le_mul_of_nonneg_left (frobenius_norm_sub_svdPolar_le_proj hF hFt hAH hBH hσ_nn
          hSVD) hden.le).trans (sylvester_proj_frobenius_le hAtilde hFt hAF hAtFt hlow hup))
/-- **Symmetric eigenvalue Procrustes commutator bound (spectral norm)**. -/
theorem symmetric_eigen_procrustes_commutator_spectralNorm_le (hA : Aᵀ = A)
    (hAtilde : (A + W)ᵀ = A + W) (hF : F.IsOrthonormalCols) (hFt : Ftilde.IsOrthonormalCols)
    (hAF : A * F = F * diagonal dA) (hAtFt : (A + W) * Ftilde = Ftilde * diagonal dAtilde)
    {lam1 : ℝ} (hA_norm : spectralNorm A ≤ lam1) (hlow : ∀ k : Fin r, lamR ≤ dA k)
    (hup : ∀ y ∈ (LinearMap.range Ftilde.toEuclideanLin)ᗮ,
      ⟪y, (A + W).toEuclideanLin y⟫_ℝ ≤ (lamNext + spectralNorm W) * ‖y‖ ^ 2)
    (hgap : spectralNorm W < lamR - lamNext) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k) (hSVD : Fᵀ * Ftilde = A_H * diagonal σ_H * B_Hᵀ) :
    spectralNorm (diagonal dA * (A_H * B_Hᵀ) - (A_H * B_Hᵀ) * diagonal dAtilde) ≤
      ((2 * lam1 + spectralNorm W) / ((lamR - lamNext) - spectralNorm W) + 1) *
        spectralNorm (W * F) :=
  symmetric_commutator_abstract hA hAtilde hF hFt hAF hAtFt hA_norm hgap spectralNorm_sub_le
    spectralNorm_mul_le spectralNorm_mul_le spectralNorm_mul_le spectralNorm_transpose
    spectralNorm_nonneg spectralNorm_nonneg (by
      have hden := sub_pos.mpr hgap; rw [le_div_iff₀ hden, mul_comm]
      exact (mul_le_mul_of_nonneg_left (spectralNorm_sub_svdPolar_le_proj hF hFt hAH hBH hσ_nn
        hSVD) hden.le).trans (sylvester_proj_spectralNorm_le hAtilde hFt hAF hAtFt hlow hup))
end SymmetricProcrustes

/-! ### 4. Canonical Top-`r` SVD Constructor and Jordan–Wielandt Eigenbasis -/
section CanonicalTopSVD
variable {m n : Type*} [Fintype m] [Fintype n]
/-- Canonical top-`r` right singular vector columns of `M : Matrix m n ℝ`. -/
noncomputable def topRightSingularCols [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) :
    Matrix n (Fin r) ℝ :=
  Matrix.of fun (j : n) (k : Fin r) ↦
    if hk : (k : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ n) then
      (M.toEuclideanLin.rightSingularBasis ⟨k.val, hk⟩).ofLp j else 0
theorem topRightSingularCols_def [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) :
    topRightSingularCols M r = Matrix.of fun (j : n) (k : Fin r) ↦
      if hk : (k : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ n) then
        (M.toEuclideanLin.rightSingularBasis ⟨k.val, hk⟩).ofLp j else 0 := by rfl
@[simp, grind =]
theorem topRightSingularCols_apply [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) (j : n) (k : Fin r) :
    topRightSingularCols M r j k = if hk : (k : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ n) then
      (M.toEuclideanLin.rightSingularBasis ⟨k.val, hk⟩).ofLp j else 0 := by rfl
/-- Canonical top-`r` left singular vector columns of `M : Matrix m n ℝ`. -/
noncomputable def topLeftSingularCols [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) :
    Matrix m (Fin r) ℝ :=
  Matrix.of fun (i : m) (k : Fin r) ↦
    if hk : (k : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ n) then
      (M.toEuclideanLin.leftSingularVector ⟨k.val, hk⟩).ofLp i else 0
theorem topLeftSingularCols_def [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) :
    topLeftSingularCols M r = Matrix.of fun (i : m) (k : Fin r) ↦
      if hk : (k : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ n) then
        (M.toEuclideanLin.leftSingularVector ⟨k.val, hk⟩).ofLp i else 0 := by rfl
@[simp, grind =]
theorem topLeftSingularCols_apply [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) (i : m) (k : Fin r) :
    topLeftSingularCols M r i k = if hk : (k : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ n) then
      (M.toEuclideanLin.leftSingularVector ⟨k.val, hk⟩).ofLp i else 0 := by rfl
/-- Canonical top-`r` singular value vector `k ↦ M.singularValue k`. -/
noncomputable def topSingularValues [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) (k : Fin r) : ℝ :=
  M.singularValue k
theorem topSingularValues_def [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) :
    topSingularValues M r = fun k : Fin r ↦ M.singularValue k := by rfl
@[simp, grind =]
theorem topSingularValues_apply [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) (k : Fin r) :
    topSingularValues M r k = M.singularValue k := by rfl
theorem topSingularValues_antitone [DecidableEq n] (M : Matrix m n ℝ) (r : ℕ) :
    Antitone (topSingularValues M r) := fun _ _ hij ↦ M.singularValue_antitone hij
theorem topSingularValues_pos [DecidableEq n] {M : Matrix m n ℝ} {r : ℕ}
    (hpos : ∀ k : Fin r, 0 < M.singularValue k) (k : Fin r) : 0 < topSingularValues M r k := hpos k

private lemma lt_min_card_of_singularValue_pos [DecidableEq n] {M : Matrix m n ℝ} {r : ℕ}
    (hpos : ∀ k : Fin r, 0 < M.singularValue k) : r ≤ min (Fintype.card m) (Fintype.card n) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Nat.zero_le _
  · have hlt := lt_min_card_of_singularValues_ne_zero (X := M) (r := r - 1)
      (hpos ⟨r - 1, Nat.sub_lt hr one_pos⟩).ne'; omega
private lemma diagonal_toEuclideanLin_single {r : ℕ} (f : Fin r → ℝ) (k : Fin r) :
    (diagonal f).toEuclideanLin (EuclideanSpace.single k 1) = f k • EuclideanSpace.single k 1 := by
  ext j; by_cases hjk : j = k <;> simp [toEuclideanLin_coord', Matrix.mulVec_diagonal, hjk]
private lemma basisFun_single {r : ℕ} (k : Fin r) :
    (EuclideanSpace.basisFun (Fin r) ℝ).toBasis k = EuclideanSpace.single k 1 := by
  ext j; simp [EuclideanSpace.basisFun_apply]
private lemma sum_ofLp_mul_eq_inner {k : Type*} [Fintype k] (u v : EuclideanSpace ℝ k) :
    ∑ i : k, u.ofLp i * v.ofLp i = ⟪u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma topRightSingularCols_single [DecidableEq n] (M : Matrix m n ℝ) {r : ℕ}
    (hr : r ≤ Fintype.card n) (k : Fin r) :
    (topRightSingularCols M r).toEuclideanLin (EuclideanSpace.single k 1) =
      M.toEuclideanLin.rightSingularBasis
        ⟨k.val, lt_of_lt_of_le k.isLt (finrank_euclideanSpace (𝕜 := ℝ) (ι := n) ▸ hr)⟩ := by
  have hk := lt_of_lt_of_le k.isLt (finrank_euclideanSpace (𝕜 := ℝ) (ι := n) ▸ hr)
  ext j; simp only [toEuclideanLin_coord', Matrix.mulVec, dotProduct, topRightSingularCols_apply,
    PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    hk, ↓reduceDIte]
private lemma topLeftSingularCols_single [DecidableEq n] (M : Matrix m n ℝ) {r : ℕ}
    (hr : r ≤ Fintype.card n) (k : Fin r) :
    (topLeftSingularCols M r).toEuclideanLin (EuclideanSpace.single k 1) =
      M.toEuclideanLin.leftSingularVector
        ⟨k.val, lt_of_lt_of_le k.isLt (finrank_euclideanSpace (𝕜 := ℝ) (ι := n) ▸ hr)⟩ := by
  have hk := lt_of_lt_of_le k.isLt (finrank_euclideanSpace (𝕜 := ℝ) (ι := n) ▸ hr)
  ext i; simp only [toEuclideanLin_coord', Matrix.mulVec, dotProduct, topLeftSingularCols_apply,
    PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    hk, ↓reduceDIte]

/-- When `r ≤ Fintype.card n`, `topRightSingularCols M r` has orthonormal columns. -/
theorem topRightSingularCols_isOrthonormalCols [DecidableEq n] (M : Matrix m n ℝ) {r : ℕ}
    (hr : r ≤ Fintype.card n) : (topRightSingularCols M r).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]; ext k₁ k₂; rw [Matrix.one_apply]
  have hk₁ := lt_of_lt_of_le k₁.isLt (finrank_euclideanSpace (𝕜 := ℝ) (ι := n) ▸ hr)
  have hk₂ := lt_of_lt_of_le k₂.isLt (finrank_euclideanSpace (𝕜 := ℝ) (ι := n) ▸ hr)
  simp only [Matrix.mul_apply, transpose_apply, topRightSingularCols_apply, hk₁, hk₂, ↓reduceDIte]
  rw [sum_ofLp_mul_eq_inner, orthonormal_iff_ite.mp M.toEuclideanLin.rightSingularBasis.orthonormal]
  simp [Fin.ext_iff]

/-- When the first `r` singular values of `M` are positive, `topLeftSingularCols M r` has
orthonormal columns. -/
theorem topLeftSingularCols_isOrthonormalCols [DecidableEq n] {M : Matrix m n ℝ} {r : ℕ}
    (hpos : ∀ k : Fin r, 0 < M.singularValue k) : (topLeftSingularCols M r).IsOrthonormalCols := by
  have hr : r ≤ Fintype.card n := (lt_min_card_of_singularValue_pos hpos).trans (min_le_right _ _)
  rw [isOrthonormalCols_iff]; ext k₁ k₂; rw [Matrix.one_apply]
  have hk₁ := lt_of_lt_of_le k₁.isLt (finrank_euclideanSpace (𝕜 := ℝ) (ι := n) ▸ hr)
  have hk₂ := lt_of_lt_of_le k₂.isLt (finrank_euclideanSpace (𝕜 := ℝ) (ι := n) ▸ hr)
  have hne : M.toEuclideanLin.singularValues k₁.val ≠ 0 :=
    fun hz ↦ (hpos k₁).ne' (by rw [singularValue_def, hz])
  simp only [Matrix.mul_apply, transpose_apply, topLeftSingularCols_apply, hk₁, hk₂, ↓reduceDIte]
  rw [sum_ofLp_mul_eq_inner, M.toEuclideanLin.inner_leftSingularVector]
  by_cases h : k₁ = k₂
  · subst h; simp [hne]
  · have hval : (k₁ : ℕ) ≠ (k₂ : ℕ) := fun hv ↦ h (Fin.ext hv)
    simp [h, hval]

/-- `M * V = U * diagonal σ` for the canonical top-`r` singular columns (`r ≤ Fintype.card n`). -/
theorem mul_topRightSingularCols [DecidableEq n] (M : Matrix m n ℝ) {r : ℕ}
    (hr : r ≤ Fintype.card n) :
    M * topRightSingularCols M r = topLeftSingularCols M r * diagonal (topSingularValues M r) := by
  classical apply Matrix.toEuclideanLin.injective
  refine (EuclideanSpace.basisFun (Fin r) ℝ).toBasis.ext fun k ↦ ?_
  rw [basisFun_single, mul_toEuclideanLin_eq', mul_toEuclideanLin_eq',
    topRightSingularCols_single M hr k, M.toEuclideanLin.apply_rightSingularBasis,
    diagonal_toEuclideanLin_single, map_smul, topLeftSingularCols_single M hr k]
  simp [topSingularValues_apply, singularValue_def]

/-- `Mᵀ * U = V * diagonal σ` for the canonical top-`r` singular columns (`r ≤ Fintype.card n`). -/
theorem transpose_mul_topLeftSingularCols [DecidableEq n] (M : Matrix m n ℝ) {r : ℕ}
    (hr : r ≤ Fintype.card n) :
    Mᵀ * topLeftSingularCols M r = topRightSingularCols M r * diagonal (topSingularValues M r) := by
  classical
  have hMt : Mᵀ.toEuclideanLin = M.toEuclideanLin.adjoint := by
    rw [show Mᵀ = Mᴴ by ext i j; simp [Matrix.conjTranspose_apply],
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  apply Matrix.toEuclideanLin.injective
  refine (EuclideanSpace.basisFun (Fin r) ℝ).toBasis.ext fun k ↦ ?_
  rw [basisFun_single, mul_toEuclideanLin_eq', mul_toEuclideanLin_eq', hMt,
    topLeftSingularCols_single M hr k, M.toEuclideanLin.adjoint_leftSingularVector,
    diagonal_toEuclideanLin_single, map_smul, topRightSingularCols_single M hr k]
  simp [topSingularValues_apply, singularValue_def]

/-- `U * diagonal σ * Vᵀ = M.truncatedSVD r` (`r ≤ Fintype.card n`). -/
theorem topLeftSingularCols_mul_diagonal_mul_transpose_topRightSingularCols [DecidableEq n]
    (M : Matrix m n ℝ) {r : ℕ} (hr : r ≤ Fintype.card n) :
    topLeftSingularCols M r * diagonal (topSingularValues M r) * (topRightSingularCols M r)ᵀ =
      M.truncatedSVD r := by
  classical apply Matrix.toEuclideanLin.injective; let b := M.toEuclideanLin.rightSingularBasis
  refine b.toBasis.ext fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis,
    PaperLib.Matrix.toEuclideanLin_truncatedSVD_rightSingularBasis,
    mul_toEuclideanLin_eq', mul_toEuclideanLin_eq',
    show (topRightSingularCols M r)ᵀ.toEuclideanLin (b j) =
      if hj : (j : ℕ) < r then EuclideanSpace.single ⟨j.val, hj⟩ (1 : ℝ) else 0 from by
      ext k; rw [show ((topRightSingularCols M r)ᵀ.toEuclideanLin (b j)).ofLp k =
          ⟪EuclideanSpace.single k (1 : ℝ), (topRightSingularCols M r)ᵀ.toEuclideanLin (b j)⟫_ℝ by
        simp [EuclideanSpace.inner_single_left], ← inner_toEuclideanLin_transpose',
        topRightSingularCols_single M hr k, orthonormal_iff_ite.mp b.orthonormal]
      by_cases hj : (j : ℕ) < r
      · simp only [hj, ↓reduceDIte, PiLp.single_apply]
        split_ifs with h1 h2 h2 <;> simp_all [Fin.ext_iff]
      · simp only [hj, ↓reduceDIte]
        have hk1 : (⟨k.val, lt_of_lt_of_le k.isLt (finrank_euclideanSpace (𝕜 := ℝ) (ι := n) ▸ hr)⟩ :
            Fin (Module.finrank ℝ (EuclideanSpace ℝ n))) ≠ j := fun h ↦
          hj (by have hv := congrArg Fin.val h; dsimp at hv; rw [← hv]; exact k.isLt)
        simp [hk1]]
  by_cases hj : (j : ℕ) < r
  · simp only [hj, ↓reduceDIte, ↓reduceIte]
    rw [diagonal_toEuclideanLin_single, map_smul, topLeftSingularCols_single M hr ⟨j.val, hj⟩,
      topSingularValues_apply, singularValue_def]
    exact (M.toEuclideanLin.apply_rightSingularBasis j).symm
  · simp [hj]

/-- Given orthonormal columns `U, V`, `(1 / √2) • Matrix.fromRows U V` has orthonormal columns. -/
theorem halfScaleFromRows_isOrthonormalCols {r : ℕ} {U : Matrix m (Fin r) ℝ}
    {V : Matrix n (Fin r) ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    ((1 / Real.sqrt 2) • fromRows U V).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    transpose_fromRows, fromCols_mul_fromRows, isOrthonormalCols_iff.mp hU,
    isOrthonormalCols_iff.mp hV, ← two_smul ℝ 1, smul_smul, half_inv_sqrt_two_mul_self]; norm_num

/-- `blockDilation M * F_half = F_half * diagonal σ` when `M * V = U * diagonal σ` and
`Mᵀ * U = V * diagonal σ`. -/
theorem blockDilation_mul_halfScaleFromRows {r : ℕ} (M : Matrix m n ℝ) {U : Matrix m (Fin r) ℝ}
    {V : Matrix n (Fin r) ℝ} {σ : Fin r → ℝ} (hMV : M * V = U * diagonal σ)
    (hMtU : Mᵀ * U = V * diagonal σ) :
    blockDilation M * ((1 / Real.sqrt 2) • fromRows U V) =
      ((1 / Real.sqrt 2) • fromRows U V) * diagonal σ := by
  rw [Matrix.mul_smul, Matrix.smul_mul, blockDilation_def,
    show Mᴴ = Mᵀ by ext i j; simp [Matrix.conjTranspose_apply], fromBlocks_mul_fromRows,
    Matrix.zero_mul, Matrix.zero_mul, zero_add, add_zero, hMV, hMtU, fromRows_mul]

/-- The same `F_half := (1/√2) • fromRows U V` is also an eigenmatrix of
`blockDilation (M.truncatedSVD r)`. -/
theorem blockDilation_truncatedSVD_mul_halfScaleFromRows [DecidableEq n] {r : ℕ}
    (M : Matrix m n ℝ) {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hSVD : U * diagonal σ * Vᵀ = M.truncatedSVD r) :
    blockDilation (M.truncatedSVD r) * ((1 / Real.sqrt 2) • fromRows U V) =
      ((1 / Real.sqrt 2) • fromRows U V) * diagonal σ := by
  refine blockDilation_mul_halfScaleFromRows (M.truncatedSVD r)
    (by rw [← hSVD, Matrix.mul_assoc (U * diagonal σ), isOrthonormalCols_iff.mp hV, Matrix.mul_one])
    (by rw [← hSVD, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
          Matrix.mul_assoc, Matrix.mul_assoc, isOrthonormalCols_iff.mp hU, Matrix.mul_one])

/-- `F_half := (1/√2) • fromRows U V` is a `Matrix.IsTopEigenBasis` of `blockDilation M`. -/
theorem isTopEigenBasis_blockDilation_halfScaleFromRows [DecidableEq m] [DecidableEq n]
    {M : Matrix m n ℝ} {r : ℕ} (hpos : ∀ k : Fin r, 0 < M.singularValue k) :
    IsTopEigenBasis (blockDilation M) r
      ((1 / Real.sqrt 2) • fromRows (topLeftSingularCols M r) (topRightSingularCols M r))
      (topSingularValues M r) := by
  have hmin := lt_min_card_of_singularValue_pos hpos; have hr_n := hmin.trans (min_le_right _ _)
  refine ⟨isHermitian_blockDilation M,
    halfScaleFromRows_isOrthonormalCols (topLeftSingularCols_isOrthonormalCols hpos)
      (topRightSingularCols_isOrthonormalCols M hr_n),
    blockDilation_mul_halfScaleFromRows M (mul_topRightSingularCols M hr_n)
      (transpose_mul_topLeftSingularCols M hr_n), topSingularValues_antitone M r, fun k hk ↦ ?_⟩
  have h := eigenvalues₀_blockDilation_of_lt_min M (k := ⟨k.val, hk⟩)
    (lt_min (Nat.lt_of_lt_of_le k.isLt (hmin.trans (min_le_left _ _)))
      (Nat.lt_of_lt_of_le k.isLt hr_n))
  simpa [topSingularValues_apply, singularValue_def] using h.symm

/-- `F_half := (1/√2) • fromRows U V` is a `Matrix.IsTopEigenBasis` of
`blockDilation (M.truncatedSVD r)`. -/
theorem isTopEigenBasis_blockDilation_truncatedSVD_halfScaleFromRows [DecidableEq m] [DecidableEq n]
    {M : Matrix m n ℝ} {r : ℕ} (hpos : ∀ k : Fin r, 0 < M.singularValue k) :
    IsTopEigenBasis (blockDilation (M.truncatedSVD r)) r
      ((1 / Real.sqrt 2) • fromRows (topLeftSingularCols M r) (topRightSingularCols M r))
      (topSingularValues M r) := by
  have hmin := lt_min_card_of_singularValue_pos hpos; have hr_n := hmin.trans (min_le_right _ _)
  have hU := topLeftSingularCols_isOrthonormalCols hpos
  have hV := topRightSingularCols_isOrthonormalCols M hr_n
  refine ⟨isHermitian_blockDilation (M.truncatedSVD r), halfScaleFromRows_isOrthonormalCols hU hV,
    blockDilation_truncatedSVD_mul_halfScaleFromRows M hU hV
      (topLeftSingularCols_mul_diagonal_mul_transpose_topRightSingularCols M hr_n),
    topSingularValues_antitone M r, fun k hk ↦ ?_⟩
  have h := (eigenvalues₀_blockDilation_of_lt_min (M.truncatedSVD r) (k := ⟨k.val, hk⟩)
    (lt_min (Nat.lt_of_lt_of_le k.isLt (hmin.trans (min_le_left _ _)))
      (Nat.lt_of_lt_of_le k.isLt hr_n))).symm
  rw [PaperLib.Matrix.singularValues_truncatedSVD,
    ite_eq_left_iff.mpr (fun hlt ↦ absurd k.isLt hlt)] at h
  simpa [topSingularValues_apply, singularValue_def] using h

private lemma inner_blockDilation_le_of_eig [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {r : ℕ} {F : Matrix (m ⊕ n) (Fin r) ℝ} {dA : Fin r → ℝ}
    (htop : IsTopEigenBasis (blockDilation A) r F dA) {c : ℝ}
    (hc : ∀ hr : r < Fintype.card (m ⊕ n), (isHermitian_blockDilation A).eigenvalues₀ ⟨r, hr⟩ ≤ c)
    {z : EuclideanSpace ℝ (m ⊕ n)} (hz : z ∈ (LinearMap.range F.toEuclideanLin)ᗮ) :
    ⟪z, (blockDilation A).toEuclideanLin z⟫_ℝ ≤ c * ‖z‖ ^ 2 := by
  by_cases hsum : Fintype.card (m ⊕ n) = r
  · rw [orthogonal_range_eq_bot_of_card_eq htop.isOrthonormalCols hsum, Submodule.mem_bot] at hz
    subst hz; simp
  · have hlt : r < Fintype.card (m ⊕ n) := lt_of_le_of_ne
      (by simpa [Fintype.card_fin] using htop.isOrthonormalCols.card_le) (Ne.symm hsum)
    exact (htop.inner_toEuclideanLin_le_eigenvalues₀_of_mem_orthogonal hlt hz).trans
      (mul_le_mul_of_nonneg_right (hc hlt) (sq_nonneg _))

/-- On `(range F_half)ᗮ`, the quadratic form of `blockDilation M` is at most
`M.singularValue r`. -/
theorem inner_blockDilation_le_singularValue_of_mem_orthogonal [DecidableEq m] [DecidableEq n]
    {M : Matrix m n ℝ} {r : ℕ} (hpos : ∀ k : Fin r, 0 < M.singularValue k)
    {z : EuclideanSpace ℝ (m ⊕ n)}
    (hz : z ∈ (LinearMap.range ((1 / Real.sqrt 2) • fromRows (topLeftSingularCols M r)
      (topRightSingularCols M r)).toEuclideanLin)ᗮ) :
    ⟪z, (blockDilation M).toEuclideanLin z⟫_ℝ ≤ M.singularValue r * ‖z‖ ^ 2 :=
  inner_blockDilation_le_of_eig (isTopEigenBasis_blockDilation_halfScaleFromRows hpos)
    (fun hlt ↦ (le_max_left _ 0).trans_eq
      (max_eigenvalues₀_blockDilation_zero_eq_singularValues M ⟨r, hlt⟩)) hz

/-- On `(range F_half)ᗮ`, the quadratic form of `blockDilation (M.truncatedSVD r)` is `≤ 0`. -/
theorem inner_blockDilation_truncatedSVD_le_zero_of_mem_orthogonal [DecidableEq m] [DecidableEq n]
    {M : Matrix m n ℝ} {r : ℕ} (hpos : ∀ k : Fin r, 0 < M.singularValue k)
    {z : EuclideanSpace ℝ (m ⊕ n)}
    (hz : z ∈ (LinearMap.range ((1 / Real.sqrt 2) • fromRows (topLeftSingularCols M r)
      (topRightSingularCols M r)).toEuclideanLin)ᗮ) :
    ⟪z, (blockDilation (M.truncatedSVD r)).toEuclideanLin z⟫_ℝ ≤ 0 :=
  (inner_blockDilation_le_of_eig (isTopEigenBasis_blockDilation_truncatedSVD_halfScaleFromRows hpos)
    (fun hlt ↦ ((le_max_left _ 0).trans_eq
      (max_eigenvalues₀_blockDilation_zero_eq_singularValues (M.truncatedSVD r) ⟨r, hlt⟩)).trans_eq
      (by
        rw [PaperLib.Matrix.singularValues_truncatedSVD,
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl r)]))
    hz).trans_eq (zero_mul _)

/-- **Canonical top-`r` SVD and Jordan–Wielandt eigenbasis existence** (packaged). -/
theorem exists_canonical_topSVD_blockDilation [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℝ) {r : ℕ} (hpos : 0 < M.singularValue (r - 1)) :
    ∃ (U : Matrix m (Fin r) ℝ) (V : Matrix n (Fin r) ℝ) (σ : Fin r → ℝ),
      (∀ k, σ k = M.singularValue k) ∧ (∀ k, 0 < σ k) ∧ Antitone σ ∧
      U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ U * diagonal σ * Vᵀ = M.truncatedSVD r ∧
      M * V = U * diagonal σ ∧ Mᵀ * U = V * diagonal σ ∧
      (let F_half := (1 / Real.sqrt 2) • fromRows U V
      F_half.IsOrthonormalCols ∧ blockDilation M * F_half = F_half * diagonal σ ∧
      blockDilation (M.truncatedSVD r) * F_half = F_half * diagonal σ ∧
      (∀ z ∈ (LinearMap.range F_half.toEuclideanLin)ᗮ,
        ⟪z, (blockDilation M).toEuclideanLin z⟫_ℝ ≤ M.singularValue r * ‖z‖ ^ 2) ∧
      (∀ z ∈ (LinearMap.range F_half.toEuclideanLin)ᗮ,
        ⟪z, (blockDilation (M.truncatedSVD r)).toEuclideanLin z⟫_ℝ ≤ 0)) := by
  have hpos_all : ∀ k : Fin r, 0 < M.singularValue k :=
    fun k ↦ lt_of_lt_of_le hpos (M.singularValue_antitone (by omega))
  have hr := (lt_min_card_of_singularValue_pos hpos_all).trans (min_le_right _ _)
  have hU := topLeftSingularCols_isOrthonormalCols hpos_all
  have hV := topRightSingularCols_isOrthonormalCols M hr
  have hSVD := topLeftSingularCols_mul_diagonal_mul_transpose_topRightSingularCols M hr
  exact ⟨_, _, topSingularValues M r, fun _ ↦ rfl, topSingularValues_pos hpos_all,
    topSingularValues_antitone M r, hU, hV, hSVD, mul_topRightSingularCols M hr,
    transpose_mul_topLeftSingularCols M hr, halfScaleFromRows_isOrthonormalCols hU hV,
    blockDilation_mul_halfScaleFromRows M (mul_topRightSingularCols M hr)
      (transpose_mul_topLeftSingularCols M hr),
    blockDilation_truncatedSVD_mul_halfScaleFromRows M hU hV hSVD,
    fun _ hz ↦ inner_blockDilation_le_singularValue_of_mem_orthogonal hpos_all hz,
    fun _ hz ↦ inner_blockDilation_truncatedSVD_le_zero_of_mem_orthogonal hpos_all hz⟩

end CanonicalTopSVD

/-! ### 5. Jordan–Wielandt Rectangular SVD Procrustes Bounds -/

section JordanWielandtProcrustes

variable {m n : Type*} [Fintype m] [Fintype n] {r : ℕ} {Lstar L E : Matrix m n ℝ}
  {Ustar U : Matrix m (Fin r) ℝ} {Vstar V : Matrix n (Fin r) ℝ} {dstar d : Fin r → ℝ}
  {A_H B_H : Matrix (Fin r) (Fin r) ℝ} {σ_H : Fin r → ℝ}

omit [Fintype m] [Fintype n] in
private lemma jw_scale_fromRows (Ustar U : Matrix m (Fin r) ℝ) (Vstar V : Matrix n (Fin r) ℝ)
    (G : Matrix (Fin r) (Fin r) ℝ) : fromRows U V - fromRows Ustar Vstar * G = Real.sqrt 2 •
      (((1 / Real.sqrt 2) • fromRows U V) - ((1 / Real.sqrt 2) • fromRows Ustar Vstar) * G) := by
  rw [smul_sub, smul_mul, smul_smul, smul_smul,
    mul_div_cancel₀ (1 : ℝ) (Real.sqrt_ne_zero'.mpr zero_lt_two), one_smul, one_smul]
omit [Fintype m] [Fintype n] in
private lemma jw_procrustes_from_sym {G : Matrix (Fin r) (Fin r) ℝ}
    {N_mat : Matrix (m ⊕ n) (Fin r) ℝ → ℝ}
    (hsmul : N_mat (fromRows U V - fromRows Ustar Vstar * G) = Real.sqrt 2 *
      N_mat (((1 / Real.sqrt 2) • fromRows U V) - ((1 / Real.sqrt 2) • fromRows Ustar Vstar) * G))
    {y w den : ℝ} (hden : 0 < den)
    (hsym : N_mat (((1 / Real.sqrt 2) • fromRows U V) -
      ((1 / Real.sqrt 2) • fromRows Ustar Vstar) * G) ≤ Real.sqrt 2 * y / den)
    (hyw : y ≤ w) : N_mat (fromRows U V - fromRows Ustar Vstar * G) ≤ 2 * w / den := by
  rw [hsmul]
  calc Real.sqrt 2 * _ ≤ Real.sqrt 2 * (Real.sqrt 2 * y / den) :=
        mul_le_mul_of_nonneg_left hsym (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * (Real.sqrt 2 * w / den) := by gcongr
    _ = 2 * w / den := by rw [mul_div_assoc', ← mul_assoc, Real.mul_self_sqrt zero_le_two]
private lemma jw_half_to_four {x w e σr : ℝ} (hσr : 0 < σr) (hw0 : 0 ≤ w) (he : e ≤ σr / 2)
    (h : x ≤ 2 * w / (σr - e)) : x ≤ (4 / σr) * w :=
  h.trans ((div_le_div_of_nonneg_left (mul_nonneg zero_le_two hw0) (half_pos hσr)
    (by linarith)).trans_eq (by ring))
private lemma singularValue_le_spectralNorm_of_add [DecidableEq n] (hL : L = Lstar + E)
    (hLstar : Lstar = Ustar * diagonal dstar * Vstarᵀ) : L.singularValue r ≤ spectralNorm E := by
  have h0 : Lstar.singularValue r = 0 := singularValue_eq_zero_of_rank_le <| by
    rw [hLstar, Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left _ _).trans
      (Ustar.rank_le_card_width.trans_eq (Fintype.card_fin r))
  have hw := (abs_sub_le_iff.mp (abs_singularValue_sub_le L Lstar r)).1
  rw [h0, sub_zero, show L - Lstar = E by rw [hL]; abel] at hw; exact hw
private lemma spectralNorm_blockDilation_mul_halfScaleFromRows_le [DecidableEq n]
    (E : Matrix m n ℝ) (hUstar : Ustar.IsOrthonormalCols) (hVstar : Vstar.IsOrthonormalCols) :
    spectralNorm (blockDilation E * ((1 / Real.sqrt 2) • fromRows Ustar Vstar)) ≤
      spectralNorm E := by
  classical
  exact (spectralNorm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_left
    (halfScaleFromRows_isOrthonormalCols hUstar hVstar).spectralNorm_le_one
    (spectralNorm_nonneg _)).trans_eq (by rw [mul_one, spectralNorm_blockDilation_eq])
open scoped Matrix.Norms.Frobenius in
private lemma frobenius_blockDilation_mul_halfScaleFromRows_le (E : Matrix m n ℝ)
    (hUstar : Ustar.IsOrthonormalCols) (hVstar : Vstar.IsOrthonormalCols) :
    ‖blockDilation E * ((1 / Real.sqrt 2) • fromRows Ustar Vstar)‖ ≤ ‖E‖ := by
  classical refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hmul : blockDilation E * ((1 / Real.sqrt 2) • fromRows Ustar Vstar) =
      (1 / Real.sqrt 2) • fromRows (E * Vstar) (Eᵀ * Ustar) := by
    rw [Matrix.mul_smul, blockDilation_def,
      show Eᴴ = Eᵀ by ext i j; simp [Matrix.conjTranspose_apply], fromBlocks_mul_fromRows,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, add_zero]
  rw [hmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
    fromRows_frobenius_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have h1 : ‖E * Vstar‖ ≤ ‖E‖ := (frobenius_norm_mul_le_mul_spectralNorm E Vstar).trans
    (mul_le_of_le_one_right (norm_nonneg _) hVstar.spectralNorm_le_one)
  have h2 : ‖Eᵀ * Ustar‖ ≤ ‖E‖ := (frobenius_norm_mul_le_mul_spectralNorm Eᵀ Ustar).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) hUstar.spectralNorm_le_one).trans_eq
      (Matrix.frobenius_norm_transpose E)
  linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
private lemma jw_blockDilation_setup [DecidableEq m] [DecidableEq n] (hL : L = Lstar + E)
    (hUstar : Ustar.IsOrthonormalCols) (hVstar : Vstar.IsOrthonormalCols)
    (hLstar : Lstar = Ustar * diagonal dstar * Vstarᵀ) (hU : U.IsOrthonormalCols)
    (hV : V.IsOrthonormalCols) (hLV : L * V = U * diagonal d) (hLtU : Lᵀ * U = V * diagonal d)
    (hL_orth : ∀ z ∈ (LinearMap.range ((1 / Real.sqrt 2) • fromRows U V).toEuclideanLin)ᗮ,
      ⟪z, (blockDilation L).toEuclideanLin z⟫_ℝ ≤ L.singularValue r * ‖z‖ ^ 2) :
    let Fstar_half := (1 / Real.sqrt 2) • fromRows Ustar Vstar
    let F_half := (1 / Real.sqrt 2) • fromRows U V
    (blockDilation Lstar + blockDilation E)ᵀ = blockDilation Lstar + blockDilation E ∧
    Fstar_half.IsOrthonormalCols ∧ F_half.IsOrthonormalCols ∧
    blockDilation Lstar * Fstar_half = Fstar_half * diagonal dstar ∧
    (blockDilation Lstar + blockDilation E) * F_half = F_half * diagonal d ∧
    (∀ y ∈ (LinearMap.range F_half.toEuclideanLin)ᗮ,
      ⟪y, (blockDilation Lstar + blockDilation E).toEuclideanLin y⟫_ℝ ≤
        (0 + spectralNorm (blockDilation E)) * ‖y‖ ^ 2) ∧
    Fstar_halfᵀ * F_half = (1 / 2 : ℝ) • ((fromRows Ustar Vstar)ᵀ * fromRows U V) := by
  refine ⟨transpose_eq_of_isHermitian
      (by rw [← blockDilation_add]; exact isHermitian_blockDilation _),
    halfScaleFromRows_isOrthonormalCols hUstar hVstar, halfScaleFromRows_isOrthonormalCols hU hV,
    blockDilation_mul_halfScaleFromRows Lstar
      (by rw [hLstar, Matrix.mul_assoc, isOrthonormalCols_iff.mp hVstar, Matrix.mul_one])
      (by rw [hLstar]; simp only [transpose_mul, transpose_transpose, diagonal_transpose,
            Matrix.mul_assoc, isOrthonormalCols_iff.mp hUstar, Matrix.mul_one]),
    by rw [← blockDilation_add, ← hL]; exact blockDilation_mul_halfScaleFromRows L hLV hLtU,
    fun y hy ↦ by
      rw [← blockDilation_add, ← hL, zero_add, spectralNorm_blockDilation_eq]
      exact (hL_orth y hy).trans
        (mul_le_mul_of_nonneg_right (singularValue_le_spectralNorm_of_add hL hLstar) (sq_nonneg _)),
    by rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        half_inv_sqrt_two_mul_self]⟩

/-- **Sharp Jordan–Wielandt SVD Procrustes bound (spectral norm)** under `spectralNorm E < σ_r`. -/
theorem jordanWielandt_procrustes_spectralNorm_le_of_lt [DecidableEq m] [DecidableEq n]
    (hL : L = Lstar + E) (hUstar : Ustar.IsOrthonormalCols) (hVstar : Vstar.IsOrthonormalCols)
    (hLstar : Lstar = Ustar * diagonal dstar * Vstarᵀ) {σr : ℝ} (hlow : ∀ k : Fin r, σr ≤ dstar k)
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hLV : L * V = U * diagonal d)
    (hLtU : Lᵀ * U = V * diagonal d)
    (hL_orth : ∀ z ∈ (LinearMap.range ((1 / Real.sqrt 2) • fromRows U V).toEuclideanLin)ᗮ,
      ⟪z, (blockDilation L).toEuclideanLin z⟫_ℝ ≤ L.singularValue r * ‖z‖ ^ 2)
    (hE : spectralNorm E < σr) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k)
    (hSVD : (1 / 2 : ℝ) • ((fromRows Ustar Vstar)ᵀ * fromRows U V) = A_H * diagonal σ_H * B_Hᵀ) :
    spectralNorm (fromRows U V - fromRows Ustar Vstar * (A_H * B_Hᵀ)) ≤
      2 * spectralNorm E / (σr - spectralNorm E) := by
  obtain ⟨hAt_sym, hFs, hF, hAF, hAtFt, hup, hhalf⟩ :=
    jw_blockDilation_setup hL hUstar hVstar hLstar hU hV hLV hLtU hL_orth
  have hsym := symmetric_procrustes_spectralNorm_le hAt_sym hFs hF hAF hAtFt hlow hup
    (by rw [sub_zero, spectralNorm_blockDilation_eq]; exact hE) hAH hBH hσ_nn (hhalf.trans hSVD)
  rw [sub_zero, spectralNorm_blockDilation_eq] at hsym
  exact jw_procrustes_from_sym (by rw [jw_scale_fromRows, spectralNorm_smul,
    abs_of_nonneg (Real.sqrt_nonneg _)]) (sub_pos.mpr hE) hsym
    (spectralNorm_blockDilation_mul_halfScaleFromRows_le E hUstar hVstar)
/-- **Jordan–Wielandt SVD Procrustes bound (spectral norm)** under `spectralNorm E ≤ σ_r / 2`. -/
theorem jordanWielandt_procrustes_spectralNorm_le [DecidableEq m] [DecidableEq n]
    (hL : L = Lstar + E) (hUstar : Ustar.IsOrthonormalCols) (hVstar : Vstar.IsOrthonormalCols)
    (hLstar : Lstar = Ustar * diagonal dstar * Vstarᵀ) {σr : ℝ} (hσr : 0 < σr)
    (hlow : ∀ k : Fin r, σr ≤ dstar k) (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hLV : L * V = U * diagonal d) (hLtU : Lᵀ * U = V * diagonal d)
    (hL_orth : ∀ z ∈ (LinearMap.range ((1 / Real.sqrt 2) • fromRows U V).toEuclideanLin)ᗮ,
      ⟪z, (blockDilation L).toEuclideanLin z⟫_ℝ ≤ L.singularValue r * ‖z‖ ^ 2)
    (hE : spectralNorm E ≤ σr / 2) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k)
    (hSVD : (1 / 2 : ℝ) • ((fromRows Ustar Vstar)ᵀ * fromRows U V) = A_H * diagonal σ_H * B_Hᵀ) :
    spectralNorm (fromRows U V - fromRows Ustar Vstar * (A_H * B_Hᵀ)) ≤ (4 / σr) * spectralNorm E :=
  jw_half_to_four hσr (spectralNorm_nonneg E) hE
    (jordanWielandt_procrustes_spectralNorm_le_of_lt hL hUstar hVstar hLstar hlow hU hV hLV hLtU
      hL_orth (lt_of_le_of_lt hE (by linarith)) hAH hBH hσ_nn hSVD)
open scoped Matrix.Norms.Frobenius in
/-- **Sharp Jordan–Wielandt SVD Procrustes bound (Frobenius norm)** under `spectralNorm E < σ_r`. -/
theorem jordanWielandt_procrustes_frobenius_le_of_lt [DecidableEq m] [DecidableEq n]
    (hL : L = Lstar + E) (hUstar : Ustar.IsOrthonormalCols) (hVstar : Vstar.IsOrthonormalCols)
    (hLstar : Lstar = Ustar * diagonal dstar * Vstarᵀ) {σr : ℝ} (hlow : ∀ k : Fin r, σr ≤ dstar k)
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hLV : L * V = U * diagonal d)
    (hLtU : Lᵀ * U = V * diagonal d)
    (hL_orth : ∀ z ∈ (LinearMap.range ((1 / Real.sqrt 2) • fromRows U V).toEuclideanLin)ᗮ,
      ⟪z, (blockDilation L).toEuclideanLin z⟫_ℝ ≤ L.singularValue r * ‖z‖ ^ 2)
    (hE : spectralNorm E < σr) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k)
    (hSVD : (1 / 2 : ℝ) • ((fromRows Ustar Vstar)ᵀ * fromRows U V) = A_H * diagonal σ_H * B_Hᵀ) :
    ‖fromRows U V - fromRows Ustar Vstar * (A_H * B_Hᵀ)‖ ≤ 2 * ‖E‖ / (σr - spectralNorm E) := by
  obtain ⟨hAt_sym, hFs, hF, hAF, hAtFt, hup, hhalf⟩ :=
    jw_blockDilation_setup hL hUstar hVstar hLstar hU hV hLV hLtU hL_orth
  have hsym := symmetric_procrustes_frobenius_le hAt_sym hFs hF hAF hAtFt hlow hup
    (by rw [sub_zero, spectralNorm_blockDilation_eq]; exact hE) hAH hBH hσ_nn (hhalf.trans hSVD)
  rw [sub_zero, spectralNorm_blockDilation_eq] at hsym
  exact jw_procrustes_from_sym (by rw [jw_scale_fromRows, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]) (sub_pos.mpr hE) hsym
    (frobenius_blockDilation_mul_halfScaleFromRows_le E hUstar hVstar)
open scoped Matrix.Norms.Frobenius in
/-- **Jordan–Wielandt SVD Procrustes bound (Frobenius norm)** under `spectralNorm E ≤ σ_r / 2`. -/
theorem jordanWielandt_procrustes_frobenius_le [DecidableEq m] [DecidableEq n]
    (hL : L = Lstar + E) (hUstar : Ustar.IsOrthonormalCols) (hVstar : Vstar.IsOrthonormalCols)
    (hLstar : Lstar = Ustar * diagonal dstar * Vstarᵀ) {σr : ℝ} (hσr : 0 < σr)
    (hlow : ∀ k : Fin r, σr ≤ dstar k) (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hLV : L * V = U * diagonal d) (hLtU : Lᵀ * U = V * diagonal d)
    (hL_orth : ∀ z ∈ (LinearMap.range ((1 / Real.sqrt 2) • fromRows U V).toEuclideanLin)ᗮ,
      ⟪z, (blockDilation L).toEuclideanLin z⟫_ℝ ≤ L.singularValue r * ‖z‖ ^ 2)
    (hE : spectralNorm E ≤ σr / 2) (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1)
    (hσ_nn : ∀ k, 0 ≤ σ_H k)
    (hSVD : (1 / 2 : ℝ) • ((fromRows Ustar Vstar)ᵀ * fromRows U V) = A_H * diagonal σ_H * B_Hᵀ) :
    ‖fromRows U V - fromRows Ustar Vstar * (A_H * B_Hᵀ)‖ ≤ (4 / σr) * ‖E‖ :=
  jw_half_to_four hσr (norm_nonneg E) hE
    (jordanWielandt_procrustes_frobenius_le_of_lt hL hUstar hVstar hLstar hlow hU hV hLV hLtU
      hL_orth (lt_of_le_of_lt hE (by linarith)) hAH hBH hσ_nn hSVD)
private lemma jw_commutator_abstract {Dstar D G H : Matrix (Fin r) (Fin r) ℝ} {σr σ1 e : ℝ}
    (he : 0 ≤ e) (hden : 0 < σr - e) (hσ1 : 0 ≤ σ1) (hDstar : spectralNorm Dstar ≤ σ1)
    (hH : spectralNorm H ≤ 1) (hGH : spectralNorm (G - H) ≤ e / (σr - e))
    (hcomm : spectralNorm (Dstar * H - H * D) ≤ e) (hdiff : spectralNorm (D - Dstar) ≤ e) :
    spectralNorm (Dstar * G - G * Dstar) ≤ (2 + 2 * σ1 / (σr - e)) * e ∧
    spectralNorm (Dstar * H - G * Dstar) ≤ (2 + σ1 / (σr - e)) * e := by
  have h2 : spectralNorm (Dstar * H - G * Dstar) ≤ (2 + σ1 / (σr - e)) * e := by
    rw [show Dstar * H - G * Dstar = (Dstar * H - H * D) + H * (D - Dstar) + (H - G) * Dstar by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
    exact (((spectralNorm_add_le _ _).trans (add_le_add (spectralNorm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hcomm ((spectralNorm_mul_le _ _).trans
        ((mul_le_mul hH hdiff (spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul e))))
        ((spectralNorm_mul_le _ _).trans
          (mul_le_mul (by rwa [spectralNorm_sub_rev]) hDstar (spectralNorm_nonneg _)
            (div_nonneg he hden.le))))).trans_eq (by ring)
  refine ⟨?_, h2⟩
  rw [show Dstar * G - G * Dstar = Dstar * (G - H) + (Dstar * H - G * Dstar) by
    rw [Matrix.mul_sub]; abel]
  exact ((spectralNorm_add_le _ _).trans (add_le_add ((spectralNorm_mul_le _ _).trans
    (mul_le_mul hDstar hGH (spectralNorm_nonneg _) hσ1)) h2)).trans_eq (by ring)
/-- **Jordan–Wielandt diagonal commutator bounds** (general matched-difference form). -/
theorem jordanWielandt_diagonal_commutator_le_of_abs_sub_le [DecidableEq m] [DecidableEq n]
    (hL : L = Lstar + E) (hUstar : Ustar.IsOrthonormalCols) (hVstar : Vstar.IsOrthonormalCols)
    (hLstar : Lstar = Ustar * diagonal dstar * Vstarᵀ) {σr σ1 : ℝ}
    (hlow : ∀ k : Fin r, σr ≤ dstar k) (hσ1_nn : 0 ≤ σ1) (hup_dstar : ∀ k : Fin r, |dstar k| ≤ σ1)
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hLV : L * V = U * diagonal d)
    (hLtU : Lᵀ * U = V * diagonal d)
    (hL_orth : ∀ z ∈ (LinearMap.range ((1 / Real.sqrt 2) • fromRows U V).toEuclideanLin)ᗮ,
      ⟪z, (blockDilation L).toEuclideanLin z⟫_ℝ ≤ L.singularValue r * ‖z‖ ^ 2)
    (hdiff : ∀ k : Fin r, |d k - dstar k| ≤ spectralNorm E) (hE : spectralNorm E < σr)
    (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1) (hσ_nn : ∀ k, 0 ≤ σ_H k)
    (hSVD : (1 / 2 : ℝ) • ((fromRows Ustar Vstar)ᵀ * fromRows U V) = A_H * diagonal σ_H * B_Hᵀ) :
    let H := (1 / 2 : ℝ) • ((fromRows Ustar Vstar)ᵀ * fromRows U V)
    let G := A_H * B_Hᵀ
    spectralNorm (diagonal dstar * G - G * diagonal dstar) ≤
      (2 + 2 * σ1 / (σr - spectralNorm E)) * spectralNorm E ∧
    spectralNorm (diagonal dstar * H - G * diagonal dstar) ≤
      (2 + σ1 / (σr - spectralNorm E)) * spectralNorm E := by
  intro H G; let Fstar_half := (1 / Real.sqrt 2) • fromRows Ustar Vstar
  let F_half := (1 / Real.sqrt 2) • fromRows U V
  obtain ⟨hAt_sym, hFs, hF, hAF, hAtFt, hup, hhalf⟩ :=
    jw_blockDilation_setup hL hUstar hVstar hLstar hU hV hLV hLtU hL_orth
  have hDK := sylvester_proj_spectralNorm_le hAt_sym hF hAF hAtFt hlow hup
  rw [sub_zero, spectralNorm_blockDilation_eq] at hDK
  have hden := sub_pos.mpr hE
  have hFT_A : Fstar_halfᵀ * blockDilation Lstar = diagonal dstar * Fstar_halfᵀ := by
    simpa only [transpose_mul, transpose_eq_of_isHermitian (isHermitian_blockDilation Lstar),
      diagonal_transpose] using congrArg transpose hAF
  have heq : diagonal dstar * H - H * diagonal d = -((blockDilation E * Fstar_half)ᵀ * F_half) := by
    dsimp only [H]; rw [← hhalf]
    calc diagonal dstar * (Fstar_halfᵀ * F_half) - (Fstar_halfᵀ * F_half) * diagonal d
        = (diagonal dstar * Fstar_halfᵀ) * F_half - Fstar_halfᵀ * (F_half * diagonal d) := by
            simp only [Matrix.mul_assoc]
      _ = Fstar_halfᵀ * blockDilation Lstar * F_half -
            Fstar_halfᵀ * ((blockDilation Lstar + blockDilation E) * F_half) := by rw [hFT_A, hAtFt]
      _ = -(Fstar_halfᵀ * blockDilation E * F_half) := by
            rw [Matrix.add_mul, Matrix.mul_add]; simp only [Matrix.mul_assoc]; abel
      _ = -((blockDilation E * Fstar_half)ᵀ * F_half) := by
            rw [transpose_mul, transpose_eq_of_isHermitian (isHermitian_blockDilation E),
              Matrix.mul_assoc]
  exact jw_commutator_abstract (spectralNorm_nonneg E) hden hσ1_nn
    (spectralNorm_diagonal_le_of_abs_le hσ1_nn hup_dstar)
    (by dsimp only [H]; rw [← hhalf]; exact (spectralNorm_mul_le _ _).trans <| (mul_le_mul
      (by rw [spectralNorm_transpose]; exact hFs.spectralNorm_le_one) hF.spectralNorm_le_one
      (spectralNorm_nonneg _) zero_le_one).trans_eq (mul_one 1))
    (by dsimp only [G, H]; rw [← hhalf, le_div_iff₀ hden, mul_comm]
        exact (mul_le_mul_of_nonneg_left (spectralNorm_sub_svdPolar_le_proj hFs hF hAH hBH hσ_nn
          (hhalf.trans hSVD)) hden.le).trans
          (hDK.trans (spectralNorm_blockDilation_mul_halfScaleFromRows_le E hUstar hVstar)))
    (by rw [heq, spectralNorm_neg]; exact (spectralNorm_mul_le _ _).trans <| (mul_le_mul (by
          rw [spectralNorm_transpose]; exact spectralNorm_blockDilation_mul_halfScaleFromRows_le E
            hUstar hVstar) hF.spectralNorm_le_one (spectralNorm_nonneg _)
          (spectralNorm_nonneg _)).trans_eq (mul_one _))
    (by rw [show diagonal d - diagonal dstar = diagonal (fun k ↦ d k - dstar k) from by
          ext i j; by_cases hij : i = j <;> simp [diagonal, hij]]
        exact spectralNorm_diagonal_le_of_abs_le (spectralNorm_nonneg E) hdiff)
private lemma singularValue_svd_eq [DecidableEq n] (hUstar : Ustar.IsOrthonormalCols)
    (hVstar : Vstar.IsOrthonormalCols) (hLstar : Lstar = Ustar * diagonal dstar * Vstarᵀ)
    (hdstar_nn : ∀ k, 0 ≤ dstar k) (hdstar_anti : Antitone dstar) (k : Fin r) :
    Lstar.singularValue k = dstar k := by
  classical rw [hLstar, Matrix.mul_assoc, hUstar.singularValue_mul_left,
    hVstar.singularValue_mul_transpose_right, singularValue_def,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_nonneg (hdstar_nn _)] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin r) ℝ) dstar (Equiv.refl _)
      (by simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_nonneg (hdstar_nn _)] using
        hdstar_anti) k
/-- **Jordan–Wielandt diagonal commutator bounds** (singular-value ordering form). -/
theorem jordanWielandt_diagonal_commutator_le [DecidableEq m] [DecidableEq n] (hL : L = Lstar + E)
    (hUstar : Ustar.IsOrthonormalCols) (hVstar : Vstar.IsOrthonormalCols)
    (hLstar : Lstar = Ustar * diagonal dstar * Vstarᵀ) (hdstar_anti : Antitone dstar) {σr σ1 : ℝ}
    (hlow : ∀ k : Fin r, σr ≤ dstar k) (hσr_nn : 0 ≤ σr) (hσ1_nn : 0 ≤ σ1)
    (hup_dstar : ∀ k : Fin r, dstar k ≤ σ1) (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hLV : L * V = U * diagonal d) (hLtU : Lᵀ * U = V * diagonal d)
    (hL_orth : ∀ z ∈ (LinearMap.range ((1 / Real.sqrt 2) • fromRows U V).toEuclideanLin)ᗮ,
      ⟪z, (blockDilation L).toEuclideanLin z⟫_ℝ ≤ L.singularValue r * ‖z‖ ^ 2)
    (hd : ∀ k : Fin r, d k = L.singularValue k) (hE : spectralNorm E < σr)
    (hAH : A_Hᵀ * A_H = 1) (hBH : B_Hᵀ * B_H = 1) (hσ_nn : ∀ k, 0 ≤ σ_H k)
    (hSVD : (1 / 2 : ℝ) • ((fromRows Ustar Vstar)ᵀ * fromRows U V) = A_H * diagonal σ_H * B_Hᵀ) :
    let H := (1 / 2 : ℝ) • ((fromRows Ustar Vstar)ᵀ * fromRows U V)
    let G := A_H * B_Hᵀ
    spectralNorm (diagonal dstar * G - G * diagonal dstar) ≤
      (2 + 2 * σ1 / (σr - spectralNorm E)) * spectralNorm E ∧
    spectralNorm (diagonal dstar * H - G * diagonal dstar) ≤
      (2 + σ1 / (σr - spectralNorm E)) * spectralNorm E := by
  have hdstar_nn : ∀ k : Fin r, 0 ≤ dstar k := fun k ↦ hσr_nn.trans (hlow k)
  refine jordanWielandt_diagonal_commutator_le_of_abs_sub_le hL hUstar hVstar hLstar hlow hσ1_nn
    (fun k ↦ by rw [abs_of_nonneg (hdstar_nn k)]; exact hup_dstar k)
    hU hV hLV hLtU hL_orth (fun k ↦ ?_) hE hAH hBH hσ_nn hSVD
  rw [hd k, ← singularValue_svd_eq hUstar hVstar hLstar hdstar_nn hdstar_anti k,
    show E = L - Lstar from by rw [hL]; abel]; exact abs_singularValue_sub_le L Lstar k
/-- **Canonical Jordan–Wielandt Procrustes package**. -/
theorem exists_canonical_jordanWielandt_procrustes_bounds [DecidableEq n] (hL : L = Lstar + E)
    (hUstar : Ustar.IsOrthonormalCols) (hVstar : Vstar.IsOrthonormalCols)
    (hLstar : Lstar = Ustar * diagonal dstar * Vstarᵀ) (hdstar_anti : Antitone dstar) {σr σ1 : ℝ}
    (hσr : 0 < σr) (hlow : ∀ k : Fin r, σr ≤ dstar k) (hσ1_nn : 0 ≤ σ1)
    (hup_dstar : ∀ k : Fin r, dstar k ≤ σ1) (hE : spectralNorm E ≤ σr / 2) :
    ∃ (U : Matrix m (Fin r) ℝ) (V : Matrix n (Fin r) ℝ) (d : Fin r → ℝ),
      U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ (∀ k, d k = L.singularValue k) ∧
      U * diagonal d * Vᵀ = L.truncatedSVD r ∧
      ∀ {A_H B_H : Matrix (Fin r) (Fin r) ℝ} {σ_H : Fin r → ℝ},
        A_Hᵀ * A_H = 1 → B_Hᵀ * B_H = 1 → (∀ k, 0 ≤ σ_H k) →
        (1 / 2 : ℝ) • ((fromRows Ustar Vstar)ᵀ * fromRows U V) = A_H * diagonal σ_H * B_Hᵀ →
        (let H := (1 / 2 : ℝ) • ((fromRows Ustar Vstar)ᵀ * fromRows U V); let G := A_H * B_Hᵀ
        spectralNorm (fromRows U V - fromRows Ustar Vstar * G) ≤ (4 / σr) * spectralNorm E ∧
        spectralNorm (diagonal dstar * G - G * diagonal dstar) ≤
          (2 + 2 * σ1 / (σr - spectralNorm E)) * spectralNorm E ∧
        spectralNorm (diagonal dstar * H - G * diagonal dstar) ≤
          (2 + σ1 / (σr - spectralNorm E)) * spectralNorm E) := by
  classical
  have hdstar_nn : ∀ k : Fin r, 0 ≤ dstar k := fun k ↦ hσr.le.trans (hlow k)
  have hpos : ∀ k : Fin r, 0 < L.singularValue k := fun k ↦ by
    have hw := (abs_sub_le_iff.mp (abs_singularValue_sub_le L Lstar k)).2
    rw [singularValue_svd_eq hUstar hVstar hLstar hdstar_nn hdstar_anti k,
      show L - Lstar = E by rw [hL]; abel] at hw; linarith [hlow k]
  have hr_n : r ≤ Fintype.card n :=
    (lt_min_card_of_singularValue_pos hpos).trans (min_le_right _ _)
  have hU := topLeftSingularCols_isOrthonormalCols hpos
  have hV := topRightSingularCols_isOrthonormalCols L hr_n
  have hLV := mul_topRightSingularCols L hr_n; have hLtU := transpose_mul_topLeftSingularCols L hr_n
  have hL_orth : ∀ z ∈ (LinearMap.range ((1 / Real.sqrt 2) • fromRows
      (topLeftSingularCols L r) (topRightSingularCols L r)).toEuclideanLin)ᗮ,
      ⟪z, (blockDilation L).toEuclideanLin z⟫_ℝ ≤ L.singularValue r * ‖z‖ ^ 2 :=
    fun _ hz ↦ inner_blockDilation_le_singularValue_of_mem_orthogonal hpos hz
  refine ⟨_, _, topSingularValues L r, hU, hV, fun _ ↦ rfl,
    topLeftSingularCols_mul_diagonal_mul_transpose_topRightSingularCols L hr_n,
    fun hAH hBH hσ_nn hSVD ↦ ?_⟩
  obtain ⟨hc1, hc2⟩ := jordanWielandt_diagonal_commutator_le hL hUstar hVstar hLstar hdstar_anti
    hlow hσr.le hσ1_nn hup_dstar hU hV hLV hLtU hL_orth (fun _ ↦ rfl)
    (lt_of_le_of_lt hE (by linarith)) hAH hBH hσ_nn hSVD
  exact ⟨jordanWielandt_procrustes_spectralNorm_le hL hUstar hVstar hLstar hσr hlow hU hV hLV hLtU
    hL_orth hE hAH hBH hσ_nn hSVD, hc1, hc2⟩

end JordanWielandtProcrustes

/-! ### 6. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

section FinTwoWitnesses
private lemma fin_two_swap_spectralNorm_le :
    spectralNorm (!![(0 : ℝ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 := by
  refine (spectralNorm_le_iff zero_le_one).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp ?_
  rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [toEuclideanLin_coord', Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply,
    cons_val', cons_val_zero, cons_val_one, Real.norm_eq_abs, sq_abs]; linarith
/-- **Positive witness for `Matrix.IsTopEigenBasis`**. -/
theorem isTopEigenBasis_diag_fin_two_witness :
    IsTopEigenBasis (diagonal (![5, 1] : Fin 2 → ℝ)) 1 !![(1 : ℝ); 0] ![5] := by
  have hF : (!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ).IsOrthonormalCols :=
    isOrthonormalCols_iff.mpr (by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two])
  refine ⟨isHermitian_of_transpose_eq (diagonal_transpose _), hF,
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one],
    fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl, fun k _ ↦ ?_⟩
  fin_cases k; rw [IsHermitian.eigenvalues₀_diagonal_two (𝕜 := ℝ) (by norm_num)]; rfl
/-- **Negative sharpness witness**: `!![(0 : ℝ); 1]` is not a top-`1` eigenbasis of
`diagonal ![5, 1]`. -/
theorem not_isTopEigenBasis_diag_fin_two_swapped_witness :
    ¬ IsTopEigenBasis (diagonal (![5, 1] : Fin 2 → ℝ)) 1 !![(0 : ℝ); 1] ![1] := by
  intro h; have h0 := h.eigenvalues₀_eq h.isHermitian 0 (by simp)
  rw [IsHermitian.eigenvalues₀_diagonal_two (𝕜 := ℝ) (by norm_num)] at h0; norm_num at h0
open scoped Matrix.Norms.Frobenius in
/-- **Non-vacuous symmetric Procrustes witness (`Fin 2`)**. -/
theorem symmetric_procrustes_fin_two_witness :
    ∃ (A W : Matrix (Fin 2) (Fin 2) ℝ) (F Ftilde : Matrix (Fin 2) (Fin 1) ℝ)
      (dA dAtilde : Fin 1 → ℝ) (A_H B_H : Matrix (Fin 1) (Fin 1) ℝ),
      Aᵀ = A ∧ (A + W)ᵀ = A + W ∧ W ≠ 0 ∧ F.IsOrthonormalCols ∧ Ftilde.IsOrthonormalCols ∧
      A * F = F * diagonal dA ∧ (A + W) * Ftilde = Ftilde * diagonal dAtilde ∧ spectralNorm W < 4 ∧
      ‖Ftilde - F * (A_H * B_Hᵀ)‖ ≤ Real.sqrt 2 * ‖W * F‖ / (4 - spectralNorm W) ∧
      ‖diagonal dA * (A_H * B_Hᵀ) - (A_H * B_Hᵀ) * diagonal dAtilde‖ ≤
        ((2 * 5 + spectralNorm W) / (4 - spectralNorm W) + 1) * ‖W * F‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![5, 1]
  let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  let F : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 0]
  have hAW : A + W = diagonal ![5, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, W]; norm_num
  have hF := isTopEigenBasis_diag_fin_two_witness.isOrthonormalCols
  have hAF := isTopEigenBasis_diag_fin_two_witness.mul_eq
  have hAtFt : (A + W) * F = F * diagonal (![5] : Fin 1 → ℝ) := by
    rw [hAW]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [F, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
  have hFt_top : IsTopEigenBasis (A + W) 1 F ![5] := by
    refine ⟨isHermitian_of_transpose_eq (by rw [hAW]; exact diagonal_transpose _), hF, hAtFt,
      fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl, fun k _ ↦ ?_⟩
    fin_cases k
    simp only [hAW,
      IsHermitian.eigenvalues₀_diagonal_two (𝕜 := ℝ) (a := 5) (b := 2) (by norm_num)]
    rfl
  have hF_orth : ∀ y ∈ (LinearMap.range F.toEuclideanLin)ᗮ,
      ⟪y, A.toEuclideanLin y⟫_ℝ ≤ 1 * ‖y‖ ^ 2 := fun y hy ↦ by
    have h :=
      isTopEigenBasis_diag_fin_two_witness.inner_toEuclideanLin_le_eigenvalues₀_of_mem_orthogonal
        (by decide : 1 < Fintype.card (Fin 2)) hy
    rwa [IsHermitian.eigenvalues₀_diagonal_two (𝕜 := ℝ) (by norm_num)] at h
  obtain ⟨A_H, B_H, σ_H, hAH, hBH, hσ_nn, hSVD⟩ := exists_real_svd (Fᵀ * F)
  have hgap : spectralNorm W < 5 - 1 := by
    linarith [spectralNorm_diagonal_le_of_abs_le zero_le_one (d := ![0, 1]) fun i ↦ by
      fin_cases i <;> norm_num]
  have hA5 : spectralNorm A ≤ 5 := spectralNorm_diagonal_le_of_abs_le (c := 5) (by norm_num)
    (d := ![5, 1]) fun i ↦ by fin_cases i <;> norm_num
  have hpro := hFt_top.symmetric_procrustes_frobenius_le (diagonal_transpose _) hF hAF
    (lamR := 5) (lamNext := 1) (fun k ↦ by fin_cases k; exact le_rfl)
    hF_orth hgap hAH hBH hσ_nn hSVD
  have hcom := symmetric_eigen_procrustes_commutator_frobenius_le (diagonal_transpose _)
    hFt_top.isSymm hF hF hAF hAtFt hA5 (lamR := 5) (lamNext := 1)
    (fun k ↦ by fin_cases k; exact le_rfl) (fun _ hy ↦
      hFt_top.inner_toEuclideanLin_add_le_of_mem_orthogonal
        (isHermitian_of_transpose_eq (diagonal_transpose _)) hF hF_orth hy) hgap hAH hBH hσ_nn hSVD
  rw [show (5 : ℝ) - 1 = 4 by norm_num] at hpro hcom
  exact ⟨A, W, F, F, ![5], ![5], A_H, B_H, diagonal_transpose _, hFt_top.isSymm,
    fun h ↦ by have h11 := congrFun (congrFun h 1) 1; norm_num [W] at h11,
    hF, hF, hAF, hAtFt, by linarith, hpro, hcom⟩

/-- **Non-vacuous Jordan–Wielandt SVD Procrustes witness (`Fin 2`)**. -/
theorem jordanWielandt_procrustes_fin_two_witness :
    ∃ (Lstar L E : Matrix (Fin 2) (Fin 2) ℝ) (Ustar U : Matrix (Fin 2) (Fin 1) ℝ)
      (Vstar V : Matrix (Fin 2) (Fin 1) ℝ) (dstar : Fin 1 → ℝ)
      (A_H B_H : Matrix (Fin 1) (Fin 1) ℝ),
      L = Lstar + E ∧ E ≠ 0 ∧ U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧
      A_Hᵀ * A_H = 1 ∧ B_Hᵀ * B_H = 1 ∧
      spectralNorm (fromRows U V - fromRows Ustar Vstar * (A_H * B_Hᵀ)) ≤ (4 / 4) * spectralNorm E ∧
      spectralNorm (diagonal dstar * (A_H * B_Hᵀ) - (A_H * B_Hᵀ) * diagonal dstar) ≤
        (2 + 2 * 4 / (4 - spectralNorm E)) * spectralNorm E := by
  let Lstar : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 0]
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let Ustar : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 0]
  have hUstar := isTopEigenBasis_diag_fin_two_witness.isOrthonormalCols
  obtain ⟨U, V, _, hU, hV, _, _, hbounds⟩ := exists_canonical_jordanWielandt_procrustes_bounds
    (Lstar := Lstar) (L := Lstar + E) (E := E) (dstar := ![4]) rfl hUstar hUstar
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Lstar, Matrix.mul_apply,
      Matrix.vecMul_diagonal, of_apply, cons_val_zero, cons_val_one])
    (fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl) (by norm_num : (0 : ℝ) < 4)
    (fun k ↦ by fin_cases k; exact le_rfl) (by norm_num : (0 : ℝ) ≤ 4)
    (fun k ↦ by fin_cases k; exact le_rfl)
    (fin_two_swap_spectralNorm_le.trans (by norm_num : (1 : ℝ) ≤ 4 / 2))
  obtain ⟨A_H, B_H, σ_H, hAH, hBH, hσ_nn, hSVD⟩ :=
    exists_real_svd ((1 / 2 : ℝ) • ((fromRows Ustar Ustar)ᵀ * fromRows U V))
  obtain ⟨h1, h2, _⟩ := hbounds hAH hBH hσ_nn hSVD
  exact ⟨Lstar, Lstar + E, E, Ustar, U, Ustar, V, ![4], A_H, B_H, rfl,
    fun h ↦ by have h01 := congrFun (congrFun h 0) 1; norm_num [E] at h01,
    hU, hV, hAH, hBH, h1, h2⟩

end FinTwoWitnesses

end Matrix
