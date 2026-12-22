/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import PaperLib.Analysis.Matrix.PencilInertia

/-!
# Symmetric Matrix Pencils, Radon–Nikodym (Nevai) Spectral Approximation, and Variational Calculus

This module develops the finite-dimensional spectral theory for real symmetric positive-definite
matrix pencils `(ML, MR)` (where `ML` is symmetric and `MR` is symmetric positive definite),
including simultaneous diagonalization, generalized Rayleigh-quotient variational calculus, and
least-squares / Radon–Nikodym (Nevai) spectral approximation. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.pencilReduced`: symmetrically reduced matrix `(CFC.sqrt MR)⁻¹ * ML * (CFC.sqrt MR)⁻¹`.
* `Matrix.pencilEigenvalues`, `Matrix.pencilEigenvector`: generalized eigenvalues and
  `MR`-orthonormal generalized eigenvectors of `(ML, MR)`.
* `Matrix.genRayleighQuotient`: generalized Rayleigh quotient `(αᵀ ML α) / (αᵀ MR α)`.
* `Matrix.lsApprox`: least-squares approximator `q(y)ᵀ MR⁻¹ b` in a finite basis family `Q`.
* `Matrix.localizedWavefunction`: Christoffel–Darboux reproducing kernel `q(x)ᵀ MR⁻¹ q(y)`.
* `Matrix.rnApprox`: Radon–Nikodym (Nevai) ratio-of-quadratic-forms approximator.
* `Matrix.pencilEigenfun`: generalized eigenfunctions `ψ^{[i]}(x) = ∑ k, v_i(k) Q_k(x)`.
* `Matrix.lebesgueWeight`: generalized Lebesgue quadrature weights `(v_iᵀ MR c₀)^2`.

## Main results

* **Simultaneous diagonalization**: `Matrix.pencilEigenvector_mulVec_eq`,
  `Matrix.dotProduct_pencilEigenvector_mulVec_right`,
  `Matrix.dotProduct_pencilEigenvector_mulVec_left`,
  `Matrix.inv_eq_sum_vecMulVec_pencilEigenvector`,
  `Matrix.inv_mul_mul_inv_eq_sum_smul_vecMulVec_pencilEigenvector`,
  `Matrix.pencilEigenvector_expand`, `Matrix.det_sub_smul_congr`.
* **Generalized Rayleigh–Ritz variational calculus**:
  `Matrix.min_pencilEigenvalue_le_genRayleighQuotient`,
  `Matrix.genRayleighQuotient_le_max_pencilEigenvalue`,
  `Matrix.pencil_quadratic_perturb_eq`, `Matrix.genRayleighQuotient_perturb_sub_eq`,
  `Matrix.hasDerivAt_genRayleighQuotient_pencilEigenvector`,
  `Matrix.pencil_second_variation_nonneg_of_min`,
  `Matrix.pencil_second_variation_nonpos_of_max`.
* **Spectral representations and basis-change invariance**:
  `Matrix.localizedWavefunction_eq_sum_pencilEigenfun`,
  `Matrix.localizedWavefunction_diag_eq_sum_sq`, `Matrix.localizedWavefunction_diag_pos`,
  `Matrix.rnApprox_eq_sum_pencilEigenfun`, `Matrix.rnApprox_eq_genRayleighQuotient`,
  `Matrix.lsApprox_eq_sum_pencilEigenfun`, `Matrix.lsApprox_mulVec_eq_sum_pencilEigenfun`,
  `Matrix.lsApprox_basis_invariant`, `Matrix.localizedWavefunction_basis_invariant`,
  `Matrix.rnApprox_basis_invariant`.
* **Range preservation, Lebesgue quadrature, and least-squares optimality**:
  `Matrix.rnApprox_nonneg_of_posSemidef`, `Matrix.le_rnApprox_of_loewner`,
  `Matrix.rnApprox_le_of_loewner`, `Matrix.min_pencilEigenvalue_le_rnApprox`,
  `Matrix.rnApprox_le_max_pencilEigenvalue`, `Matrix.sum_lebesgueWeight`,
  `Matrix.sum_pencilEigenvalues_mul_lebesgueWeight`, `Matrix.ls_quadratic_minimizer`.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, `doi:10.56021/9781421407944`, ISBN 978-1-4214-0794-4.
* G. H. Golub and G. Meurant, *Matrices, Moments and Quadrature with Applications*, Princeton
  University Press, Princeton, NJ, 2010, `doi:10.1515/9781400833887`, ISBN 978-0-691-14341-5.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, `doi:10.1093/oso/9780198506720.001.0001`, ISBN 978-0-19-850672-0.
* Aleksandr Vasilievich Bobyl, Andrei Georgievich Zabrodskii, Mikhail Evgenievich Kompan,
  Vladislav Gennadievich Malyshkin, Olga Valentinovna Novikova, et al., *Generalized
  Radon--Nikodym Spectral Approach. Application to Relaxation Dynamics Study*, arXiv:1611.07386
  (2016) (source licensed under CC BY 4.0).

## Tags

matrix pencil, generalized eigenvalue, Rayleigh quotient, Christoffel-Darboux kernel,
Radon-Nikodym approximation, Nevai operator, least squares
-/

public section

open scoped Matrix MatrixOrder

namespace Matrix

/-! ### 1. Symmetric Positive-Definite Matrix Pencil Diagonalization -/

section PencilDiagonalization

variable {ι : Type*} [Fintype ι]

private lemma dotProduct_mulVec_symm {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u v : ι → ℝ) :
    dotProduct u (M *ᵥ v) = dotProduct v (M *ᵥ u) := by
  have hsym : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hM.eq
  rw [dotProduct_mulVec, ← vecMul_transpose, hsym, dotProduct_comm]

private lemma dotProduct_transpose_mul_mul_mulVec {κ : Type*} [Fintype κ]
    (M : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (u v : κ → ℝ) :
    dotProduct u ((Cᵀ * M * C) *ᵥ v) = dotProduct (C *ᵥ u) (M *ᵥ (C *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma dotProduct_mulVec_mulVec_of_transpose_eq {B M : Matrix ι ι ℝ} (hB : Bᵀ = B)
    (u v : ι → ℝ) :
    dotProduct (B *ᵥ u) (M *ᵥ (B *ᵥ v)) = dotProduct u ((B * M * B) *ᵥ v) := by
  rw [← hB]
  calc dotProduct (Bᵀ *ᵥ u) (M *ᵥ (Bᵀ *ᵥ v))
      = dotProduct (u ᵥ* B) (M *ᵥ (Bᵀ *ᵥ v)) := by rw [← vecMul_transpose, transpose_transpose]
    _ = dotProduct u (B *ᵥ (M *ᵥ (Bᵀ *ᵥ v))) := by rw [← dotProduct_mulVec]
    _ = dotProduct u ((Bᵀ * M * Bᵀ) *ᵥ v) := by rw [hB, mulVec_mulVec, mulVec_mulVec]

private lemma posDef_dotProduct_mulVec_pos {MR : Matrix ι ι ℝ} (hR : MR.PosDef)
    {α : ι → ℝ} (hα : α ≠ 0) : 0 < dotProduct α (MR *ᵥ α) := by
  simpa only [star_trivial] using hR.dotProduct_mulVec_pos hα

private lemma cfcSqrt_isHermitian
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint]
    (M : Matrix ι ι ℝ) : (CFC.sqrt M).IsHermitian :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian

private lemma cfcSqrt_mul_self_eq
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint]
    {MR : Matrix ι ι ℝ} (hR : MR.PosDef) :
    CFC.sqrt MR * CFC.sqrt MR = MR :=
  CFC.sqrt_mul_sqrt_self MR hR.posSemidef.nonneg

variable [DecidableEq ι]

private lemma posDef_isUnit_det {MR : Matrix ι ι ℝ} (hR : MR.PosDef) : IsUnit MR.det :=
  (isUnit_iff_isUnit_det MR).mp hR.isUnit

private lemma cfcSqrt_inv_transpose (M : Matrix ι ι ℝ) :
    ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (cfcSqrt_isHermitian M).inv.eq

private lemma cfcSqrt_inv_mul_inv_eq {MR : Matrix ι ι ℝ} (hR : MR.PosDef) :
    (CFC.sqrt MR)⁻¹ * (CFC.sqrt MR)⁻¹ = MR⁻¹ := by
  set S : Matrix ι ι ℝ := CFC.sqrt MR
  have hS : IsUnit S.det := hR.posDef_cfcSqrt.2
  have hSsq : S * S = MR := cfcSqrt_mul_self_eq hR
  have hmul : (S⁻¹ * S⁻¹) * MR = 1 := by
    rw [← hSsq, Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹ S S, nonsing_inv_mul S hS,
      Matrix.one_mul, nonsing_inv_mul S hS]
  exact (inv_eq_left_inv hmul).symm

private lemma cfcSqrt_inv_mul_right_mul_inv {MR : Matrix ι ι ℝ} (hR : MR.PosDef) :
    (CFC.sqrt MR)⁻¹ * MR * (CFC.sqrt MR)⁻¹ = 1 := by
  have hS : IsUnit (CFC.sqrt MR).det := hR.posDef_cfcSqrt.2
  calc (CFC.sqrt MR)⁻¹ * MR * (CFC.sqrt MR)⁻¹
      = (CFC.sqrt MR)⁻¹ * (CFC.sqrt MR * CFC.sqrt MR) * (CFC.sqrt MR)⁻¹ := by
          rw [cfcSqrt_mul_self_eq hR]
    _ = ((CFC.sqrt MR)⁻¹ * CFC.sqrt MR) * (CFC.sqrt MR * (CFC.sqrt MR)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hS, mul_nonsing_inv _ hS, Matrix.mul_one]

/-- The symmetrically reduced matrix `(CFC.sqrt MR)⁻¹ * ML * (CFC.sqrt MR)⁻¹` of a real matrix
pencil `(ML, MR)`. -/
@[expose] noncomputable def pencilReduced (ML MR : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt MR)⁻¹ * ML * (CFC.sqrt MR)⁻¹

/-- Definitional unfolding of `Matrix.pencilReduced`. -/
theorem pencilReduced_def (ML MR : Matrix ι ι ℝ) :
    pencilReduced ML MR = (CFC.sqrt MR)⁻¹ * ML * (CFC.sqrt MR)⁻¹ := rfl

/-- `pencilReduced ML MR` is symmetric whenever `ML` is symmetric. -/
theorem isHermitian_pencilReduced {ML : Matrix ι ι ℝ} (hL : ML.IsHermitian) (MR : Matrix ι ι ℝ) :
    (pencilReduced ML MR).IsHermitian := by
  rw [pencilReduced_def]
  simpa only [cfcSqrt_inv_transpose MR] using
    isHermitian_transpose_mul_mul (CFC.sqrt MR)⁻¹ hL

/-- The generalized eigenvalues of a real symmetric positive-definite matrix pencil `(ML, MR)`,
defined as the eigenvalues of `pencilReduced ML MR`. -/
@[expose] noncomputable def pencilEigenvalues {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (_hR : MR.PosDef) : ι → ℝ :=
  (isHermitian_pencilReduced hL MR).eigenvalues

/-- Definitional unfolding of `Matrix.pencilEigenvalues`. -/
theorem pencilEigenvalues_def {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian) (hR : MR.PosDef) :
    pencilEigenvalues hL hR = (isHermitian_pencilReduced hL MR).eigenvalues := rfl

/-- The `i`-th `MR`-orthonormal generalized eigenvector of `(ML, MR)`, defined by mapping the
`i`-th orthonormal eigenvector of `pencilReduced ML MR` through `(CFC.sqrt MR)⁻¹`. -/
@[expose] noncomputable def pencilEigenvector {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (_hR : MR.PosDef) (i : ι) : ι → ℝ :=
  (CFC.sqrt MR)⁻¹ *ᵥ ((isHermitian_pencilReduced hL MR).eigenvectorBasis i).ofLp

/-- Definitional unfolding of `Matrix.pencilEigenvector`. -/
theorem pencilEigenvector_def {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian) (hR : MR.PosDef)
    (i : ι) :
    pencilEigenvector hL hR i =
      (CFC.sqrt MR)⁻¹ *ᵥ ((isHermitian_pencilReduced hL MR).eigenvectorBasis i).ofLp := rfl

/-- **Generalized eigenvalue equation**: `ML *ᵥ v_i = λ_i • (MR *ᵥ v_i)`. -/
theorem pencilEigenvector_mulVec_eq {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian) (hR : MR.PosDef)
    (i : ι) :
    ML *ᵥ pencilEigenvector hL hR i =
      pencilEigenvalues hL hR i • (MR *ᵥ pencilEigenvector hL hR i) := by
  set hH := isHermitian_pencilReduced hL MR
  set u := (hH.eigenvectorBasis i).ofLp
  have hS : IsUnit (CFC.sqrt MR).det := hR.posDef_cfcSqrt.2
  have heig : pencilReduced ML MR *ᵥ u = hH.eigenvalues i • u := hH.mulVec_eigenvectorBasis i
  have hleft : CFC.sqrt MR *ᵥ (pencilReduced ML MR *ᵥ u) =
      ML *ᵥ pencilEigenvector hL hR i := by
    rw [mulVec_mulVec, pencilReduced_def, pencilEigenvector_def, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.one_mul, mulVec_mulVec]
  have hSmat : MR * (CFC.sqrt MR)⁻¹ = CFC.sqrt MR := by
    calc MR * (CFC.sqrt MR)⁻¹
        = (CFC.sqrt MR * CFC.sqrt MR) * (CFC.sqrt MR)⁻¹ := by rw [cfcSqrt_mul_self_eq hR]
      _ = CFC.sqrt MR * (CFC.sqrt MR * (CFC.sqrt MR)⁻¹) := by rw [Matrix.mul_assoc]
      _ = CFC.sqrt MR := by rw [mul_nonsing_inv _ hS, Matrix.mul_one]
  have hright : CFC.sqrt MR *ᵥ (hH.eigenvalues i • u) =
      pencilEigenvalues hL hR i • (MR *ᵥ pencilEigenvector hL hR i) := by
    rw [mulVec_smul, pencilEigenvalues_def, pencilEigenvector_def, mulVec_mulVec, hSmat]
  rw [← hleft, heig, hright]

/-- **`MR`-orthonormality of generalized eigenvectors**:
`dotProduct (v_i) (MR *ᵥ v_j) = if i = j then 1 else 0`. -/
theorem dotProduct_pencilEigenvector_mulVec_right {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (i j : ι) :
    dotProduct (pencilEigenvector hL hR i) (MR *ᵥ pencilEigenvector hL hR j) =
      if i = j then 1 else 0 := by
  set hH := isHermitian_pencilReduced hL MR
  set bi := hH.eigenvectorBasis i
  set bj := hH.eigenvectorBasis j
  rw [pencilEigenvector_def, pencilEigenvector_def,
    dotProduct_mulVec_mulVec_of_transpose_eq (cfcSqrt_inv_transpose MR),
    cfcSqrt_inv_mul_right_mul_inv hR, one_mulVec]
  have hinner : dotProduct bi.ofLp bj.ofLp = inner ℝ bi bj := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hinner]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  · rw [ite_eq_right hij, hH.eigenvectorBasis.orthonormal.2 hij]

/-- **`ML`-orthogonality of generalized eigenvectors**:
`dotProduct (v_i) (ML *ᵥ v_j) = if i = j then λ_i else 0`. -/
theorem dotProduct_pencilEigenvector_mulVec_left {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (i j : ι) :
    dotProduct (pencilEigenvector hL hR i) (ML *ᵥ pencilEigenvector hL hR j) =
      if i = j then pencilEigenvalues hL hR i else 0 := by
  rw [pencilEigenvector_mulVec_eq, dotProduct_smul, smul_eq_mul,
    dotProduct_pencilEigenvector_mulVec_right]
  split_ifs with hij
  · subst hij; rw [mul_one]
  · rw [mul_zero]

private lemma dotProduct_pencilEigenvector_mulVec_left_eq {ML MR : Matrix ι ι ℝ}
    (hL : ML.IsHermitian) (hR : MR.PosDef) (i : ι) (α : ι → ℝ) :
    dotProduct (pencilEigenvector hL hR i) (ML *ᵥ α) =
      pencilEigenvalues hL hR i * dotProduct (pencilEigenvector hL hR i) (MR *ᵥ α) := by
  calc dotProduct (pencilEigenvector hL hR i) (ML *ᵥ α)
      = dotProduct α (ML *ᵥ pencilEigenvector hL hR i) := dotProduct_mulVec_symm hL _ _
    _ = dotProduct α (pencilEigenvalues hL hR i • (MR *ᵥ pencilEigenvector hL hR i)) := by
          rw [pencilEigenvector_mulVec_eq]
    _ = pencilEigenvalues hL hR i * dotProduct α (MR *ᵥ pencilEigenvector hL hR i) := by
          rw [dotProduct_smul, smul_eq_mul]
    _ = pencilEigenvalues hL hR i * dotProduct (pencilEigenvector hL hR i) (MR *ᵥ α) := by
          rw [dotProduct_mulVec_symm hR.isHermitian]

/-- Every generalized eigenvector is nonzero. -/
theorem pencilEigenvector_ne_zero {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian) (hR : MR.PosDef)
    (i : ι) : pencilEigenvector hL hR i ≠ 0 := by
  intro h0
  have h1 := dotProduct_pencilEigenvector_mulVec_right hL hR i i
  rw [h0, ite_eq_left rfl, zero_dotProduct] at h1
  norm_num at h1

private lemma cfcSqrt_inv_mul_eigenvectorUnitary_apply {ML MR : Matrix ι ι ℝ}
    (hL : ML.IsHermitian) (hR : MR.PosDef) (r i : ι) :
    ((CFC.sqrt MR)⁻¹ * ((isHermitian_pencilReduced hL MR).eigenvectorUnitary : Matrix ι ι ℝ)) r i =
      pencilEigenvector hL hR i r := by
  rw [pencilEigenvector_def, mulVec, dotProduct, Matrix.mul_apply]
  rfl

/-- Exact spectral resolution of `MR⁻¹` in terms of generalized eigenvectors:
`(MR⁻¹) j k = ∑ i, v_i j * v_i k`. -/
theorem inv_eq_sum_vecMulVec_pencilEigenvector {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (j k : ι) :
    MR⁻¹ j k = ∑ i : ι, pencilEigenvector hL hR i j * pencilEigenvector hL hR i k := by
  set hH := isHermitian_pencilReduced hL MR
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    have h1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hstar : (↑(star hH.eigenvectorUnitary) : Matrix ι ι ℝ) = Uᵀ := by
      rw [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    simpa only [U, hstar] using h1
  have hA : (CFC.sqrt MR)⁻¹ * U * ((CFC.sqrt MR)⁻¹ * U)ᵀ = MR⁻¹ := by
    calc (CFC.sqrt MR)⁻¹ * U * ((CFC.sqrt MR)⁻¹ * U)ᵀ
        = (CFC.sqrt MR)⁻¹ * (U * Uᵀ) * ((CFC.sqrt MR)⁻¹)ᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
      _ = (CFC.sqrt MR)⁻¹ * (CFC.sqrt MR)⁻¹ := by
            rw [hU, Matrix.mul_one, cfcSqrt_inv_transpose]
      _ = MR⁻¹ := cfcSqrt_inv_mul_inv_eq hR
  rw [← hA, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transpose_apply, cfcSqrt_inv_mul_eigenvectorUnitary_apply hL hR j i,
    cfcSqrt_inv_mul_eigenvectorUnitary_apply hL hR k i]

/-- Exact spectral resolution of `MR⁻¹ * ML * MR⁻¹` in terms of generalized eigenpairs:
`(MR⁻¹ * ML * MR⁻¹) j k = ∑ i, λ_i * v_i j * v_i k`. -/
theorem inv_mul_mul_inv_eq_sum_smul_vecMulVec_pencilEigenvector {ML MR : Matrix ι ι ℝ}
    (hL : ML.IsHermitian) (hR : MR.PosDef) (j k : ι) :
    (MR⁻¹ * ML * MR⁻¹) j k =
      ∑ i : ι, pencilEigenvalues hL hR i *
        pencilEigenvector hL hR i j * pencilEigenvector hL hR i k := by
  set hH := isHermitian_pencilReduced hL MR
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hspec : pencilReduced ML MR = U * diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hs
  have hA : (CFC.sqrt MR)⁻¹ * U * diagonal hH.eigenvalues * ((CFC.sqrt MR)⁻¹ * U)ᵀ =
      MR⁻¹ * ML * MR⁻¹ := by
    calc (CFC.sqrt MR)⁻¹ * U * diagonal hH.eigenvalues * ((CFC.sqrt MR)⁻¹ * U)ᵀ
        = (CFC.sqrt MR)⁻¹ * (U * diagonal hH.eigenvalues * Uᵀ) * ((CFC.sqrt MR)⁻¹)ᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
      _ = (CFC.sqrt MR)⁻¹ * pencilReduced ML MR * (CFC.sqrt MR)⁻¹ := by
            rw [← hspec, cfcSqrt_inv_transpose]
      _ = ((CFC.sqrt MR)⁻¹ * (CFC.sqrt MR)⁻¹) * ML * ((CFC.sqrt MR)⁻¹ * (CFC.sqrt MR)⁻¹) := by
            simp only [pencilReduced_def, Matrix.mul_assoc]
      _ = MR⁻¹ * ML * MR⁻¹ := by rw [cfcSqrt_inv_mul_inv_eq hR]
  rw [← hA, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_diagonal, transpose_apply, cfcSqrt_inv_mul_eigenvectorUnitary_apply hL hR j i,
    cfcSqrt_inv_mul_eigenvectorUnitary_apply hL hR k i, pencilEigenvalues_def]
  ring

/-- Every vector `α : ι → ℝ` expands uniquely in the generalized eigenbasis as
`α = ∑ i, (dotProduct (v_i) (MR *ᵥ α)) • v_i`. -/
theorem pencilEigenvector_expand {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian) (hR : MR.PosDef)
    (α : ι → ℝ) :
    α = ∑ i : ι, dotProduct (pencilEigenvector hL hR i) (MR *ᵥ α) • pencilEigenvector hL hR i := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : α j = (MR⁻¹ *ᵥ (MR *ᵥ α)) j := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (posDef_isUnit_det hR), one_mulVec]
  rw [h1, mulVec, dotProduct]
  calc ∑ k : ι, MR⁻¹ j k * (MR *ᵥ α) k
      = ∑ k : ι, (∑ i : ι, pencilEigenvector hL hR i j * pencilEigenvector hL hR i k) *
          (MR *ᵥ α) k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [inv_eq_sum_vecMulVec_pencilEigenvector hL hR j k]
    _ = ∑ k : ι, ∑ i : ι, pencilEigenvector hL hR i j *
          (pencilEigenvector hL hR i k * (MR *ᵥ α) k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : ι, ∑ k : ι, pencilEigenvector hL hR i j *
          (pencilEigenvector hL hR i k * (MR *ᵥ α) k) := Finset.sum_comm
    _ = ∑ i : ι, dotProduct (pencilEigenvector hL hR i) (MR *ᵥ α) *
          pencilEigenvector hL hR i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, mul_comm, dotProduct]

/-- Congruence transformation of the generalized characteristic determinant:
`det (Cᵀ * ML * C - λ • (Cᵀ * MR * C)) = (det C)^2 * det (ML - λ • MR)`. -/
theorem det_sub_smul_congr (ML MR C : Matrix ι ι ℝ) (t : ℝ) :
    (Cᵀ * ML * C - t • (Cᵀ * MR * C)).det = C.det ^ 2 * (ML - t • MR).det := by
  have hfac : Cᵀ * ML * C - t • (Cᵀ * MR * C) = Cᵀ * (ML - t • MR) * C := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hfac, det_mul, det_mul, det_transpose]
  ring

end PencilDiagonalization

/-! ### 2. Generalized Rayleigh Quotient and Variational Calculus -/

section RayleighVariational

variable {ι : Type*} [Fintype ι]

/-- The generalized Rayleigh quotient `(αᵀ ML α) / (αᵀ MR α)` of a matrix pencil `(ML, MR)`. -/
@[expose] noncomputable def genRayleighQuotient (ML MR : Matrix ι ι ℝ) (α : ι → ℝ) : ℝ :=
  dotProduct α (ML *ᵥ α) / dotProduct α (MR *ᵥ α)

/-- Definitional unfolding of `Matrix.genRayleighQuotient`. -/
theorem genRayleighQuotient_def (ML MR : Matrix ι ι ℝ) (α : ι → ℝ) :
    genRayleighQuotient ML MR α = dotProduct α (ML *ᵥ α) / dotProduct α (MR *ᵥ α) := rfl

/-- The generalized Rayleigh quotient is invariant under scaling by a nonzero scalar. -/
theorem genRayleighQuotient_smul (ML MR : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) (α : ι → ℝ) :
    genRayleighQuotient ML MR (c • α) = genRayleighQuotient ML MR α := by
  rw [genRayleighQuotient_def, genRayleighQuotient_def, mulVec_smul, mulVec_smul,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  rw [show c * (c * dotProduct α (ML *ᵥ α)) = (c * c) * dotProduct α (ML *ᵥ α) by ring,
    show c * (c * dotProduct α (MR *ᵥ α)) = (c * c) * dotProduct α (MR *ᵥ α) by ring,
    mul_div_mul_left _ _ hc2]

/-- Congruence invariance of the generalized Rayleigh quotient:
`R_{(Cᵀ ML C, Cᵀ MR C)}(α) = R_{(ML, MR)}(C *ᵥ α)`. -/
theorem genRayleighQuotient_congr {κ : Type*} [Fintype κ] (ML MR : Matrix ι ι ℝ)
    (C : Matrix ι κ ℝ) (α : κ → ℝ) :
    genRayleighQuotient (Cᵀ * ML * C) (Cᵀ * MR * C) α =
      genRayleighQuotient ML MR (C *ᵥ α) := by
  rw [genRayleighQuotient_def, genRayleighQuotient_def,
    dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_mul_mulVec]

/-- **Exact quadratic perturbation identity around a generalized eigenpair**:
if `ML *ᵥ v = λ • (MR *ᵥ v)` with `ML`, `MR` symmetric, then for every perturbation `δ`,
`(v + δ)ᵀ ML (v + δ) - λ * (v + δ)ᵀ MR (v + δ) = δᵀ (ML - λ • MR) δ`.
In particular, the first-order cross term `2 * (vᵀ ML δ - λ * vᵀ MR δ)` vanishes identically. -/
theorem pencil_quadratic_perturb_eq {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.IsHermitian) {v : ι → ℝ} {lam : ℝ} (hv : ML *ᵥ v = lam • (MR *ᵥ v))
    (δ : ι → ℝ) :
    dotProduct (v + δ) (ML *ᵥ (v + δ)) - lam * dotProduct (v + δ) (MR *ᵥ (v + δ)) =
      dotProduct δ ((ML - lam • MR) *ᵥ δ) := by
  have hcrossL : dotProduct v (ML *ᵥ δ) = dotProduct δ (ML *ᵥ v) := dotProduct_mulVec_symm hL v δ
  have hcrossR : dotProduct v (MR *ᵥ δ) = dotProduct δ (MR *ᵥ v) := dotProduct_mulVec_symm hR v δ
  simp only [mulVec_add, add_dotProduct, dotProduct_add, sub_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hcrossL, hcrossR, hv]
  ring

variable [DecidableEq ι]

/-- Evaluating the generalized Rayleigh quotient at the `i`-th generalized eigenvector gives the
`i`-th generalized eigenvalue `λ_i`. -/
@[simp, grind =]
theorem genRayleighQuotient_pencilEigenvector {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (i : ι) :
    genRayleighQuotient ML MR (pencilEigenvector hL hR i) = pencilEigenvalues hL hR i := by
  rw [genRayleighQuotient_def, dotProduct_pencilEigenvector_mulVec_left,
    dotProduct_pencilEigenvector_mulVec_right, ite_eq_left rfl, ite_eq_left rfl, div_one]

/-- Exact eigenbasis expansion of the denominator quadratic form:
`αᵀ MR α = ∑ i, (v_iᵀ MR α)^2`. -/
theorem dotProduct_mulVec_right_eq_sum_sq {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (α : ι → ℝ) :
    dotProduct α (MR *ᵥ α) = ∑ i : ι, dotProduct (pencilEigenvector hL hR i) (MR *ᵥ α) ^ 2 := by
  calc dotProduct α (MR *ᵥ α)
      = dotProduct (∑ i : ι, dotProduct (pencilEigenvector hL hR i) (MR *ᵥ α) •
          pencilEigenvector hL hR i) (MR *ᵥ α) := by
          rw [← pencilEigenvector_expand hL hR α]
    _ = ∑ i : ι, dotProduct (pencilEigenvector hL hR i) (MR *ᵥ α) ^ 2 := by
          simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, sq]

/-- Exact eigenbasis expansion of the numerator quadratic form:
`αᵀ ML α = ∑ i, λ_i * (v_iᵀ MR α)^2`. -/
theorem dotProduct_mulVec_left_eq_sum_mul_sq {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (α : ι → ℝ) :
    dotProduct α (ML *ᵥ α) =
      ∑ i : ι, pencilEigenvalues hL hR i *
        dotProduct (pencilEigenvector hL hR i) (MR *ᵥ α) ^ 2 := by
  calc dotProduct α (ML *ᵥ α)
      = dotProduct (∑ i : ι, dotProduct (pencilEigenvector hL hR i) (MR *ᵥ α) •
          pencilEigenvector hL hR i) (ML *ᵥ α) := by
          rw [← pencilEigenvector_expand hL hR α]
    _ = ∑ i : ι, dotProduct (pencilEigenvector hL hR i) (MR *ᵥ α) *
          dotProduct (pencilEigenvector hL hR i) (ML *ᵥ α) := by
          simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    _ = ∑ i : ι, pencilEigenvalues hL hR i *
          dotProduct (pencilEigenvector hL hR i) (MR *ᵥ α) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dotProduct_pencilEigenvector_mulVec_left_eq hL hR i α]
          ring

/-- Existence of an index attaining the minimum generalized eigenvalue on a nonempty finite index
set. -/
theorem exists_min_pencilEigenvalue [Nonempty ι] {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) :
    ∃ i₀ : ι, ∀ i : ι, pencilEigenvalues hL hR i₀ ≤ pencilEigenvalues hL hR i := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_min_image Finset.univ (pencilEigenvalues hL hR) Finset.univ_nonempty
  exact ⟨i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩

/-- Existence of an index attaining the maximum generalized eigenvalue on a nonempty finite index
set. -/
theorem exists_max_pencilEigenvalue [Nonempty ι] {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) :
    ∃ i₀ : ι, ∀ i : ι, pencilEigenvalues hL hR i ≤ pencilEigenvalues hL hR i₀ := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (pencilEigenvalues hL hR) Finset.univ_nonempty
  exact ⟨i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩

/-- **Rayleigh–Ritz global lower bound**: for every lower bound `m ≤ λ_i` and every nonzero `α`,
`m ≤ genRayleighQuotient ML MR α`. -/
theorem min_pencilEigenvalue_le_genRayleighQuotient {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) {m : ℝ} (hm : ∀ i : ι, m ≤ pencilEigenvalues hL hR i)
    {α : ι → ℝ} (hα : α ≠ 0) :
    m ≤ genRayleighQuotient ML MR α := by
  rw [genRayleighQuotient_def, le_div_iff₀ (posDef_dotProduct_mulVec_pos hR hα),
    dotProduct_mulVec_right_eq_sum_sq hL hR α,
    dotProduct_mulVec_left_eq_sum_mul_sq hL hR α, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)

/-- **Rayleigh–Ritz global upper bound**: for every upper bound `λ_i ≤ M` and every nonzero `α`,
`genRayleighQuotient ML MR α ≤ M`. -/
theorem genRayleighQuotient_le_max_pencilEigenvalue {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) {M : ℝ} (hM : ∀ i : ι, pencilEigenvalues hL hR i ≤ M)
    {α : ι → ℝ} (hα : α ≠ 0) :
    genRayleighQuotient ML MR α ≤ M := by
  rw [genRayleighQuotient_def, div_le_iff₀ (posDef_dotProduct_mulVec_pos hR hα),
    dotProduct_mulVec_right_eq_sum_sq hL hR α,
    dotProduct_mulVec_left_eq_sum_mul_sq hL hR α, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)

/-- **Exact Rayleigh-quotient variation around an eigenpair**:
for `v_i + t • δ` with positive `MR`-norm,
`R(v_i + t • δ) - λ_i = t^2 * (δᵀ (ML - λ_i • MR) δ) / ((v_i + t • δ)ᵀ MR (v_i + t • δ))`. -/
theorem genRayleighQuotient_perturb_sub_eq {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (i : ι) (δ : ι → ℝ) (t : ℝ)
    (hne : pencilEigenvector hL hR i + t • δ ≠ 0) :
    genRayleighQuotient ML MR (pencilEigenvector hL hR i + t • δ) - pencilEigenvalues hL hR i =
      t ^ 2 * dotProduct δ ((ML - pencilEigenvalues hL hR i • MR) *ᵥ δ) /
        dotProduct (pencilEigenvector hL hR i + t • δ)
          (MR *ᵥ (pencilEigenvector hL hR i + t • δ)) := by
  have hden : dotProduct (pencilEigenvector hL hR i + t • δ)
      (MR *ᵥ (pencilEigenvector hL hR i + t • δ)) ≠ 0 :=
    (posDef_dotProduct_mulVec_pos hR hne).ne'
  rw [genRayleighQuotient_def, div_sub' hden,
    mul_comm (dotProduct (pencilEigenvector hL hR i + t • δ) _),
    pencil_quadratic_perturb_eq hL hR.isHermitian (pencilEigenvector_mulVec_eq hL hR i) (t • δ)]
  congr 1
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- **First-order stationarity of every generalized eigenstate**:
the directional derivative of `t ↦ genRayleighQuotient ML MR (v_i + t • δ)` at `t = 0` is `0`. -/
theorem hasDerivAt_genRayleighQuotient_pencilEigenvector {ML MR : Matrix ι ι ℝ}
    (hL : ML.IsHermitian) (hR : MR.PosDef) (i : ι) (δ : ι → ℝ) :
    HasDerivAt (fun t : ℝ ↦ genRayleighQuotient ML MR (pencilEigenvector hL hR i + t • δ)) 0 0 := by
  set v := pencilEigenvector hL hR i
  set lam := pencilEigenvalues hL hR i
  -- Step 1: Expand numerator and denominator as explicit quadratic polynomials in `t`.
  have hcrossL : dotProduct v (ML *ᵥ δ) = dotProduct δ (ML *ᵥ v) := dotProduct_mulVec_symm hL v δ
  have hcrossR : dotProduct v (MR *ᵥ δ) = dotProduct δ (MR *ᵥ v) :=
    dotProduct_mulVec_symm hR.isHermitian v δ
  have hδMLv : dotProduct δ (ML *ᵥ v) = lam * dotProduct δ (MR *ᵥ v) := by
    rw [pencilEigenvector_mulVec_eq, dotProduct_smul, smul_eq_mul]
  have hnum_eq : ∀ t : ℝ,
      dotProduct (v + t • δ) (ML *ᵥ (v + t • δ)) =
        lam + 2 * (lam * dotProduct δ (MR *ᵥ v)) * t + dotProduct δ (ML *ᵥ δ) * t ^ 2 := by
    intro t
    have hvL : dotProduct v (ML *ᵥ v) = lam := by
      have h := dotProduct_pencilEigenvector_mulVec_left hL hR i i
      rwa [ite_eq_left rfl] at h
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hcrossL, hδMLv, hvL]
    ring
  have hden_eq : ∀ t : ℝ,
      dotProduct (v + t • δ) (MR *ᵥ (v + t • δ)) =
        1 + 2 * dotProduct δ (MR *ᵥ v) * t + dotProduct δ (MR *ᵥ δ) * t ^ 2 := by
    intro t
    have hvR : dotProduct v (MR *ᵥ v) = 1 := by
      have h := dotProduct_pencilEigenvector_mulVec_right hL hR i i
      rwa [ite_eq_left rfl] at h
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hcrossR, hvR]
    ring
  have hfun : (fun t : ℝ ↦ genRayleighQuotient ML MR (v + t • δ)) =
      fun t : ℝ ↦
        (lam + 2 * (lam * dotProduct δ (MR *ᵥ v)) * t + dotProduct δ (ML *ᵥ δ) * t ^ 2) /
          (1 + 2 * dotProduct δ (MR *ᵥ v) * t + dotProduct δ (MR *ᵥ δ) * t ^ 2) := by
    ext t
    rw [genRayleighQuotient_def, hnum_eq t, hden_eq t]
  rw [hfun]
  -- Step 2: Differentiate the rational function at `t = 0` via the quotient rule.
  have hd_quad : ∀ (a b c : ℝ),
      HasDerivAt (fun t : ℝ ↦ a + b * t + c * t ^ 2) b 0 := by
    intro a b c
    have h1 : HasDerivAt (fun t : ℝ ↦ a + b * t) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a
    have h2 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul c
    have h3 : HasDerivAt (fun t : ℝ ↦ (a + b * t) + c * t ^ 2) (b + 0) 0 := h1.add h2
    simpa only [add_zero] using h3
  have hd_num := hd_quad lam (2 * (lam * dotProduct δ (MR *ᵥ v))) (dotProduct δ (ML *ᵥ δ))
  have hd_den := hd_quad 1 (2 * dotProduct δ (MR *ᵥ v)) (dotProduct δ (MR *ᵥ δ))
  convert hd_num.div hd_den (by norm_num) using 1
  ring

private lemma dotProduct_sub_smul_mulVec_eq_sum {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (lam : ℝ) (δ : ι → ℝ) :
    dotProduct δ ((ML - lam • MR) *ᵥ δ) =
      ∑ i : ι, (pencilEigenvalues hL hR i - lam) *
        dotProduct (pencilEigenvector hL hR i) (MR *ᵥ δ) ^ 2 := by
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_left_eq_sum_mul_sq hL hR δ,
    dotProduct_mulVec_right_eq_sum_sq hL hR δ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Second-order nonnegativity at a global minimum eigenstate**:
if `λ_{i₀} ≤ λ_i` for all `i`, then `δᵀ (ML - λ_{i₀} • MR) δ ≥ 0` for every `δ`. -/
theorem pencil_second_variation_nonneg_of_min {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) {i₀ : ι}
    (hmin : ∀ i : ι, pencilEigenvalues hL hR i₀ ≤ pencilEigenvalues hL hR i) (δ : ι → ℝ) :
    0 ≤ dotProduct δ ((ML - pencilEigenvalues hL hR i₀ • MR) *ᵥ δ) := by
  rw [dotProduct_sub_smul_mulVec_eq_sum hL hR]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hmin i)) (sq_nonneg _)

/-- **Second-order nonpositivity at a global maximum eigenstate**:
if `λ_i ≤ λ_{i₀}` for all `i`, then `δᵀ (ML - λ_{i₀} • MR) δ ≤ 0` for every `δ`. -/
theorem pencil_second_variation_nonpos_of_max {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) {i₀ : ι}
    (hmax : ∀ i : ι, pencilEigenvalues hL hR i ≤ pencilEigenvalues hL hR i₀) (δ : ι → ℝ) :
    dotProduct δ ((ML - pencilEigenvalues hL hR i₀ • MR) *ᵥ δ) ≤ 0 := by
  rw [dotProduct_sub_smul_mulVec_eq_sum hL hR]
  exact Finset.sum_nonpos fun i _ ↦
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax i)) (sq_nonneg _)

end RayleighVariational

/-! ### 3. Least-Squares, Localized Wavefunction, and Radon–Nikodym (Nevai) Approximators -/

section Approximators

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

/-- Least-squares approximator `A_LS(y) = ∑ i j, Q_i(y) (MR⁻¹)_{ij} b_j` built from a Gram matrix
`MR`, moment vector `b`, and basis family `Q : ι → X → ℝ`. -/
@[expose] noncomputable def lsApprox (MR : Matrix ι ι ℝ) (b : ι → ℝ) (Q : ι → X → ℝ) (y : X) : ℝ :=
  dotProduct (fun i ↦ Q i y) (MR⁻¹ *ᵥ b)

/-- Definitional unfolding of `Matrix.lsApprox`. -/
theorem lsApprox_def (MR : Matrix ι ι ℝ) (b : ι → ℝ) (Q : ι → X → ℝ) (y : X) :
    lsApprox MR b Q y = dotProduct (fun i ↦ Q i y) (MR⁻¹ *ᵥ b) := rfl

/-- Localized wavefunction (Christoffel–Darboux reproducing kernel)
`ψ_y(x) = ∑ i j, Q_i(x) (MR⁻¹)_{ij} Q_j(y)`. -/
@[expose] noncomputable def localizedWavefunction (MR : Matrix ι ι ℝ) (Q : ι → X → ℝ)
    (y x : X) : ℝ :=
  dotProduct (fun i ↦ Q i x) (MR⁻¹ *ᵥ (fun j ↦ Q j y))

/-- Definitional unfolding of `Matrix.localizedWavefunction`. -/
theorem localizedWavefunction_def (MR : Matrix ι ι ℝ) (Q : ι → X → ℝ) (y x : X) :
    localizedWavefunction MR Q y x = dotProduct (fun i ↦ Q i x) (MR⁻¹ *ᵥ (fun j ↦ Q j y)) := rfl

/-- Radon–Nikodym (Nevai) approximator
`A_RN(y) = (q(y)ᵀ MR⁻¹ ML MR⁻¹ q(y)) / (q(y)ᵀ MR⁻¹ q(y))` where `q(y)_i = Q_i(y)`. -/
@[expose] noncomputable def rnApprox (ML MR : Matrix ι ι ℝ) (Q : ι → X → ℝ) (y : X) : ℝ :=
  dotProduct (MR⁻¹ *ᵥ (fun i ↦ Q i y)) (ML *ᵥ (MR⁻¹ *ᵥ (fun j ↦ Q j y))) /
    dotProduct (fun i ↦ Q i y) (MR⁻¹ *ᵥ (fun j ↦ Q j y))

/-- Definitional unfolding of `Matrix.rnApprox`. -/
theorem rnApprox_def (ML MR : Matrix ι ι ℝ) (Q : ι → X → ℝ) (y : X) :
    rnApprox ML MR Q y =
      dotProduct (MR⁻¹ *ᵥ (fun i ↦ Q i y)) (ML *ᵥ (MR⁻¹ *ᵥ (fun j ↦ Q j y))) /
        dotProduct (fun i ↦ Q i y) (MR⁻¹ *ᵥ (fun j ↦ Q j y)) := rfl

/-- The `i`-th generalized eigenfunction `ψ^{[i]}(x) = ∑ k, v_i(k) Q_k(x)` of `(ML, MR)` in the
basis `Q`. -/
@[expose] noncomputable def pencilEigenfun {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (Q : ι → X → ℝ) (i : ι) (x : X) : ℝ :=
  ∑ k : ι, pencilEigenvector hL hR i k * Q k x

/-- Definitional unfolding of `Matrix.pencilEigenfun`. -/
theorem pencilEigenfun_def {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian) (hR : MR.PosDef)
    (Q : ι → X → ℝ) (i : ι) (x : X) :
    pencilEigenfun hL hR Q i x = ∑ k : ι, pencilEigenvector hL hR i k * Q k x := rfl

omit [DecidableEq ι] in
private lemma dotProduct_mulVec_of_spectral_sum (A : Matrix ι ι ℝ) (w : ι → ℝ)
    (v : ι → ι → ℝ) (hA : ∀ j k : ι, A j k = ∑ i : ι, w i * v i j * v i k) (a b : ι → ℝ) :
    dotProduct a (A *ᵥ b) =
      ∑ i : ι, w i * ((∑ j : ι, v i j * a j) * (∑ k : ι, v i k * b k)) := by
  rw [dotProduct]
  calc ∑ j : ι, a j * (A *ᵥ b) j
      = ∑ j : ι, ∑ k : ι, a j * (A j k * b k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mulVec, dotProduct, Finset.mul_sum]
    _ = ∑ j : ι, ∑ k : ι, ∑ i : ι, w i * ((v i j * a j) * (v i k * b k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hA j k, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ j : ι, ∑ i : ι, ∑ k : ι, w i * ((v i j * a j) * (v i k * b k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι, ∑ k : ι, w i * ((v i j * a j) * (v i k * b k)) := Finset.sum_comm
    _ = ∑ i : ι, w i * ((∑ j : ι, v i j * a j) * (∑ k : ι, v i k * b k)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]

/-- **Christoffel–Darboux reproducing-kernel identity**:
`ψ_y(x) = ∑ i, ψ^{[i]}(x) * ψ^{[i]}(y)`. -/
theorem localizedWavefunction_eq_sum_pencilEigenfun {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (Q : ι → X → ℝ) (y x : X) :
    localizedWavefunction MR Q y x =
      ∑ i : ι, pencilEigenfun hL hR Q i x * pencilEigenfun hL hR Q i y := by
  rw [localizedWavefunction_def,
    dotProduct_mulVec_of_spectral_sum MR⁻¹ (fun _ ↦ 1) (pencilEigenvector hL hR)
      (fun j k ↦ by simpa only [one_mul] using inv_eq_sum_vecMulVec_pencilEigenvector hL hR j k)]
  simp only [one_mul, pencilEigenfun_def]

/-- On the diagonal, the localized wavefunction equals the sum of squared eigenfunctions
(the reciprocal Christoffel function): `ψ_y(y) = ∑ i, (ψ^{[i]}(y))^2`. -/
theorem localizedWavefunction_diag_eq_sum_sq {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (Q : ι → X → ℝ) (y : X) :
    localizedWavefunction MR Q y y = ∑ i : ι, pencilEigenfun hL hR Q i y ^ 2 := by
  rw [localizedWavefunction_eq_sum_pencilEigenfun hL hR Q y y]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [sq]

/-- Positivity of `ψ_y(y)` whenever `MR` is positive definite and `Q · y` is nonzero. -/
theorem localizedWavefunction_diag_pos {MR : Matrix ι ι ℝ} (hR : MR.PosDef) (Q : ι → X → ℝ)
    {y : X} (hy : ∃ i : ι, Q i y ≠ 0) :
    0 < localizedWavefunction MR Q y y := by
  rw [localizedWavefunction_def]
  have hne : (fun i : ι ↦ Q i y) ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hy
    exact hi (congrFun h0 i)
  exact posDef_dotProduct_mulVec_pos hR.inv hne

/-- The numerator of `rnApprox ML MR Q y` equals `∑ i, λ_i * (ψ^{[i]}(y))^2`. -/
theorem rnApprox_num_eq_sum_pencilEigenfun {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (Q : ι → X → ℝ) (y : X) :
    dotProduct (MR⁻¹ *ᵥ (fun i ↦ Q i y)) (ML *ᵥ (MR⁻¹ *ᵥ (fun j ↦ Q j y))) =
      ∑ i : ι, pencilEigenvalues hL hR i * pencilEigenfun hL hR Q i y ^ 2 := by
  have hsymInv : (MR⁻¹)ᵀ = MR⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.inv.eq
  rw [dotProduct_mulVec_mulVec_of_transpose_eq hsymInv,
    dotProduct_mulVec_of_spectral_sum (MR⁻¹ * ML * MR⁻¹) (pencilEigenvalues hL hR)
      (pencilEigenvector hL hR) (inv_mul_mul_inv_eq_sum_smul_vecMulVec_pencilEigenvector hL hR)]
  simp only [pencilEigenfun_def, sq]

/-- **Spectral identity for the Radon–Nikodym approximator**:
`A_RN(y) = (∑ i, λ_i * (ψ^{[i]}(y))^2) / (∑ i, (ψ^{[i]}(y))^2)`. -/
theorem rnApprox_eq_sum_pencilEigenfun {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (Q : ι → X → ℝ) (y : X) :
    rnApprox ML MR Q y =
      (∑ i : ι, pencilEigenvalues hL hR i * pencilEigenfun hL hR Q i y ^ 2) /
        (∑ i : ι, pencilEigenfun hL hR Q i y ^ 2) := by
  rw [rnApprox_def, rnApprox_num_eq_sum_pencilEigenfun hL hR Q y,
    ← localizedWavefunction_def, localizedWavefunction_diag_eq_sum_sq hL hR Q y]

/-- `rnApprox ML MR Q y` equals the generalized Rayleigh quotient of `(ML, MR)` evaluated at
`α = MR⁻¹ *ᵥ q(y)`. -/
theorem rnApprox_eq_genRayleighQuotient {ML MR : Matrix ι ι ℝ} (hR : MR.PosDef) (Q : ι → X → ℝ)
    (y : X) :
    rnApprox ML MR Q y = genRayleighQuotient ML MR (MR⁻¹ *ᵥ (fun i ↦ Q i y)) := by
  rw [rnApprox_def, genRayleighQuotient_def]
  congr 1
  have hden : dotProduct (MR⁻¹ *ᵥ (fun i ↦ Q i y)) (MR *ᵥ (MR⁻¹ *ᵥ (fun j ↦ Q j y))) =
      dotProduct (fun i ↦ Q i y) (MR⁻¹ *ᵥ (fun j ↦ Q j y)) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (posDef_isUnit_det hR), one_mulVec, dotProduct_comm]
  exact hden.symm

/-- **Spectral identity for least-squares approximation (general moment vector)**:
`A_LS(y) = ∑ i, ψ^{[i]}(y) * dotProduct (v_i) b`. -/
theorem lsApprox_eq_sum_pencilEigenfun {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (b : ι → ℝ) (Q : ι → X → ℝ) (y : X) :
    lsApprox MR b Q y =
      ∑ i : ι, pencilEigenfun hL hR Q i y * dotProduct (pencilEigenvector hL hR i) b := by
  rw [lsApprox_def,
    dotProduct_mulVec_of_spectral_sum MR⁻¹ (fun _ ↦ 1) (pencilEigenvector hL hR)
      (fun j k ↦ by simpa only [one_mul] using inv_eq_sum_vecMulVec_pencilEigenvector hL hR j k)]
  simp only [one_mul, pencilEigenfun_def, dotProduct]

/-- **Spectral identity for least-squares approximation when `b = ML *ᵥ c₀`** (representing
`⟨g Q_j⟩ = ∑_k ⟨g Q_j Q_k⟩ c₀(k)` when `1 = ∑_k c₀(k) Q_k`):
`A_LS(y) = ∑ i, λ_i * ψ^{[i]}(y) * dotProduct (v_i) (MR *ᵥ c₀)`. -/
theorem lsApprox_mulVec_eq_sum_pencilEigenfun {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (c₀ : ι → ℝ) (Q : ι → X → ℝ) (y : X) :
    lsApprox MR (ML *ᵥ c₀) Q y =
      ∑ i : ι, pencilEigenvalues hL hR i * pencilEigenfun hL hR Q i y *
        dotProduct (pencilEigenvector hL hR i) (MR *ᵥ c₀) := by
  rw [lsApprox_eq_sum_pencilEigenfun hL hR (ML *ᵥ c₀) Q y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_pencilEigenvector_mulVec_left_eq hL hR i c₀]
  ring

private lemma inv_congr_eq {MR C : Matrix ι ι ℝ} (hR : IsUnit MR.det) (hC : IsUnit C.det) :
    (Cᵀ * MR * C)⁻¹ = C⁻¹ * MR⁻¹ * (Cᵀ)⁻¹ := by
  have hCT : IsUnit (Cᵀ).det := by rw [det_transpose]; exact hC
  have hprod : (C⁻¹ * MR⁻¹ * (Cᵀ)⁻¹) * (Cᵀ * MR * C) = 1 := by
    calc (C⁻¹ * MR⁻¹ * (Cᵀ)⁻¹) * (Cᵀ * MR * C)
        = C⁻¹ * (MR⁻¹ * (((Cᵀ)⁻¹ * Cᵀ) * MR)) * C := by simp only [Matrix.mul_assoc]
      _ = C⁻¹ * ((MR⁻¹ * MR) * C) := by
            rw [nonsing_inv_mul _ hCT, Matrix.one_mul, Matrix.mul_assoc]
      _ = C⁻¹ * C := by rw [nonsing_inv_mul _ hR, Matrix.one_mul]
      _ = 1 := nonsing_inv_mul _ hC
  exact inv_eq_left_inv hprod

private lemma transformed_basis_eval' {κ : Type*} [Fintype κ] (C : Matrix κ κ ℝ)
    (Q : κ → X → ℝ) (y : X) :
    (fun j ↦ ∑ k : κ, C k j * Q k y) = Cᵀ *ᵥ (fun k ↦ Q k y) := by
  ext j
  rw [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [transpose_apply]

/-- **Basis-change invariance of least-squares approximation**: replacing `Q` by
`Q'_j(x) = ∑ k, C k j * Q k x` with invertible `C` and transforming `MR ↦ Cᵀ MR C`, `b ↦ Cᵀ *ᵥ b`
leaves `lsApprox` unchanged. -/
theorem lsApprox_basis_invariant {MR C : Matrix ι ι ℝ} (hR : IsUnit MR.det) (hC : IsUnit C.det)
    (b : ι → ℝ) (Q : ι → X → ℝ) (y : X) :
    lsApprox (Cᵀ * MR * C) (Cᵀ *ᵥ b) (fun j x ↦ ∑ k : ι, C k j * Q k x) y =
      lsApprox MR b Q y := by
  have hCT : IsUnit (Cᵀ).det := by rw [det_transpose]; exact hC
  rw [lsApprox_def, lsApprox_def, transformed_basis_eval', inv_congr_eq hR hC]
  calc dotProduct (Cᵀ *ᵥ (fun k ↦ Q k y)) ((C⁻¹ * MR⁻¹ * (Cᵀ)⁻¹) *ᵥ (Cᵀ *ᵥ b))
      = dotProduct (Cᵀ *ᵥ (fun k ↦ Q k y)) ((C⁻¹ * MR⁻¹) *ᵥ b) := by
          rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hCT, Matrix.mul_one]
    _ = dotProduct ((fun k ↦ Q k y) ᵥ* C) ((C⁻¹ * MR⁻¹) *ᵥ b) := by
          rw [← vecMul_transpose, transpose_transpose]
    _ = dotProduct (fun k ↦ Q k y) (C *ᵥ ((C⁻¹ * MR⁻¹) *ᵥ b)) := by
          rw [← dotProduct_mulVec]
    _ = dotProduct (fun k ↦ Q k y) (MR⁻¹ *ᵥ b) := by
          rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hC, Matrix.one_mul]

/-- **Basis-change invariance of the localized wavefunction**: replacing `Q` by
`Q'_j(x) = ∑ k, C k j * Q k x` with invertible `C` and `MR ↦ Cᵀ MR C` leaves
`localizedWavefunction` unchanged. -/
theorem localizedWavefunction_basis_invariant {MR C : Matrix ι ι ℝ} (hR : IsUnit MR.det)
    (hC : IsUnit C.det) (Q : ι → X → ℝ) (y x : X) :
    localizedWavefunction (Cᵀ * MR * C) (fun j z ↦ ∑ k : ι, C k j * Q k z) y x =
      localizedWavefunction MR Q y x := by
  have h := lsApprox_basis_invariant hR hC (fun j ↦ Q j y) Q x
  simpa only [lsApprox_def, localizedWavefunction_def, transformed_basis_eval'] using h

/-- **Basis-change invariance of the Radon–Nikodym approximator**: replacing `Q` by
`Q'_j(x) = ∑ k, C k j * Q k x` with invertible `C` and transforming
`(ML, MR) ↦ (Cᵀ ML C, Cᵀ MR C)` leaves `rnApprox` unchanged. -/
theorem rnApprox_basis_invariant {ML MR C : Matrix ι ι ℝ} (hR : IsUnit MR.det) (hC : IsUnit C.det)
    (Q : ι → X → ℝ) (y : X) :
    rnApprox (Cᵀ * ML * C) (Cᵀ * MR * C) (fun j z ↦ ∑ k : ι, C k j * Q k z) y =
      rnApprox ML MR Q y := by
  have hCT : IsUnit (Cᵀ).det := by rw [det_transpose]; exact hC
  have hden : dotProduct (fun i ↦ ∑ k : ι, C k i * Q k y)
      ((Cᵀ * MR * C)⁻¹ *ᵥ (fun j ↦ ∑ k : ι, C k j * Q k y)) =
      dotProduct (fun i ↦ Q i y) (MR⁻¹ *ᵥ (fun j ↦ Q j y)) :=
    localizedWavefunction_basis_invariant hR hC Q y y
  rw [rnApprox_def, rnApprox_def, hden]
  congr 1
  rw [transformed_basis_eval', inv_congr_eq hR hC]
  have hvec : (C⁻¹ * MR⁻¹ * (Cᵀ)⁻¹) *ᵥ (Cᵀ *ᵥ fun k ↦ Q k y) =
      C⁻¹ *ᵥ (MR⁻¹ *ᵥ fun k ↦ Q k y) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hCT, Matrix.mul_one, ← mulVec_mulVec]
  rw [hvec, dotProduct_transpose_mul_mul_mulVec, mulVec_mulVec, mul_nonsing_inv _ hC, one_mulVec]

/-- **Sign preservation of the Radon–Nikodym approximator**: if `ML` is positive semidefinite and
`MR` is positive definite, then `0 ≤ rnApprox ML MR Q y` for every `y : X`. -/
theorem rnApprox_nonneg_of_posSemidef {ML MR : Matrix ι ι ℝ} (hL : ML.PosSemidef) (hR : MR.PosDef)
    (Q : ι → X → ℝ) (y : X) :
    0 ≤ rnApprox ML MR Q y := by
  rw [rnApprox_def]
  have hnum : 0 ≤ dotProduct (MR⁻¹ *ᵥ (fun i ↦ Q i y)) (ML *ᵥ (MR⁻¹ *ᵥ (fun j ↦ Q j y))) := by
    simpa only [star_trivial] using
      (posSemidef_iff_dotProduct_mulVec.mp hL).2 (MR⁻¹ *ᵥ (fun i ↦ Q i y))
  have hden : 0 ≤ dotProduct (fun i ↦ Q i y) (MR⁻¹ *ᵥ (fun j ↦ Q j y)) := by
    simpa only [star_trivial] using
      (posSemidef_iff_dotProduct_mulVec.mp hR.inv.posSemidef).2 (fun i ↦ Q i y)
  exact div_nonneg hnum hden

private lemma inv_mulVec_ne_zero_of_exists_ne_zero {MR : Matrix ι ι ℝ} (hR : MR.PosDef)
    (Q : ι → X → ℝ) {y : X} (hy : ∃ i : ι, Q i y ≠ 0) :
    MR⁻¹ *ᵥ (fun i ↦ Q i y) ≠ 0 := by
  have hq : (fun i ↦ Q i y) ≠ 0 := by
    intro h0; obtain ⟨i, hi⟩ := hy; exact hi (congrFun h0 i)
  intro h0
  have := congrArg (MR *ᵥ ·) h0
  rw [mulVec_mulVec, mul_nonsing_inv _ (posDef_isUnit_det hR), one_mulVec, mulVec_zero] at this
  exact hq this

/-- **Lower range preservation (Loewner lower bound)**: if `c * (vᵀ MR v) ≤ vᵀ ML v` for all `v`,
then `c ≤ rnApprox ML MR Q y` whenever `∃ i, Q i y ≠ 0`. -/
theorem le_rnApprox_of_loewner {ML MR : Matrix ι ι ℝ} (hR : MR.PosDef) {c : ℝ}
    (hc : ∀ v : ι → ℝ, c * dotProduct v (MR *ᵥ v) ≤ dotProduct v (ML *ᵥ v))
    (Q : ι → X → ℝ) {y : X} (hy : ∃ i : ι, Q i y ≠ 0) :
    c ≤ rnApprox ML MR Q y := by
  rw [rnApprox_eq_genRayleighQuotient hR Q y, genRayleighQuotient_def,
    le_div_iff₀ (posDef_dotProduct_mulVec_pos hR (inv_mulVec_ne_zero_of_exists_ne_zero hR Q hy))]
  exact hc (MR⁻¹ *ᵥ (fun i ↦ Q i y))

/-- **Upper range preservation (Loewner upper bound)**: if `vᵀ ML v ≤ C * (vᵀ MR v)` for all `v`,
then `rnApprox ML MR Q y ≤ C` whenever `∃ i, Q i y ≠ 0`. -/
theorem rnApprox_le_of_loewner {ML MR : Matrix ι ι ℝ} (hR : MR.PosDef) {C : ℝ}
    (hC : ∀ v : ι → ℝ, dotProduct v (ML *ᵥ v) ≤ C * dotProduct v (MR *ᵥ v))
    (Q : ι → X → ℝ) {y : X} (hy : ∃ i : ι, Q i y ≠ 0) :
    rnApprox ML MR Q y ≤ C := by
  rw [rnApprox_eq_genRayleighQuotient hR Q y, genRayleighQuotient_def,
    div_le_iff₀ (posDef_dotProduct_mulVec_pos hR (inv_mulVec_ne_zero_of_exists_ne_zero hR Q hy))]
  exact hC (MR⁻¹ *ᵥ (fun i ↦ Q i y))

/-- **Spectral range lower bound for `rnApprox`**: `m ≤ rnApprox ML MR Q y` whenever `m ≤ λ_i`
for all `i` and `∃ i, Q i y ≠ 0`. In particular, `A_RN(y)` cannot diverge outside the
interpolation interval. -/
theorem min_pencilEigenvalue_le_rnApprox {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) {m : ℝ} (hm : ∀ i : ι, m ≤ pencilEigenvalues hL hR i)
    (Q : ι → X → ℝ) {y : X} (hy : ∃ i : ι, Q i y ≠ 0) :
    m ≤ rnApprox ML MR Q y := by
  rw [rnApprox_eq_genRayleighQuotient hR Q y]
  exact min_pencilEigenvalue_le_genRayleighQuotient hL hR hm
    (inv_mulVec_ne_zero_of_exists_ne_zero hR Q hy)

/-- **Spectral range upper bound for `rnApprox`**: `rnApprox ML MR Q y ≤ M` whenever `λ_i ≤ M`
for all `i` and `∃ i, Q i y ≠ 0`. -/
theorem rnApprox_le_max_pencilEigenvalue {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) {M : ℝ} (hM : ∀ i : ι, pencilEigenvalues hL hR i ≤ M)
    (Q : ι → X → ℝ) {y : X} (hy : ∃ i : ι, Q i y ≠ 0) :
    rnApprox ML MR Q y ≤ M := by
  rw [rnApprox_eq_genRayleighQuotient hR Q y]
  exact genRayleighQuotient_le_max_pencilEigenvalue hL hR hM
    (inv_mulVec_ne_zero_of_exists_ne_zero hR Q hy)

/-- Generalized Lebesgue quadrature weight `w_i = (v_iᵀ MR c₀)^2` associated with a
constant-function representation `c₀ : ι → ℝ` (so `⟨ψ^{[i]}⟩ = v_iᵀ MR c₀`). -/
@[expose] noncomputable def lebesgueWeight {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (c₀ : ι → ℝ) (i : ι) : ℝ :=
  dotProduct (pencilEigenvector hL hR i) (MR *ᵥ c₀) ^ 2

/-- Definitional unfolding of `Matrix.lebesgueWeight`. -/
theorem lebesgueWeight_def {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian) (hR : MR.PosDef)
    (c₀ : ι → ℝ) (i : ι) :
    lebesgueWeight hL hR c₀ i = dotProduct (pencilEigenvector hL hR i) (MR *ᵥ c₀) ^ 2 := rfl

/-- Every generalized Lebesgue quadrature weight is nonnegative. -/
theorem lebesgueWeight_nonneg {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian) (hR : MR.PosDef)
    (c₀ : ι → ℝ) (i : ι) :
    0 ≤ lebesgueWeight hL hR c₀ i :=
  sq_nonneg _

/-- **Lebesgue quadrature mass conservation**: `∑ i, w_i = c₀ᵀ MR c₀` (corresponding to
`∑ i, ⟨ψ^{[i]}⟩^2 = ⟨1⟩`). -/
theorem sum_lebesgueWeight {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian) (hR : MR.PosDef)
    (c₀ : ι → ℝ) :
    ∑ i : ι, lebesgueWeight hL hR c₀ i = dotProduct c₀ (MR *ᵥ c₀) :=
  (dotProduct_mulVec_right_eq_sum_sq hL hR c₀).symm

/-- **Lebesgue integral quadrature formula**: `∑ i, λ_i * w_i = c₀ᵀ ML c₀` (corresponding to
`⟨g⟩ = ∑ i, λ_i * ⟨ψ^{[i]}⟩^2`). -/
theorem sum_pencilEigenvalues_mul_lebesgueWeight {ML MR : Matrix ι ι ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) (c₀ : ι → ℝ) :
    ∑ i : ι, pencilEigenvalues hL hR i * lebesgueWeight hL hR c₀ i = dotProduct c₀ (ML *ᵥ c₀) :=
  (dotProduct_mulVec_left_eq_sum_mul_sq hL hR c₀).symm

/-- **Least-squares quadratic optimality**: for positive-definite `MR`, `α* = MR⁻¹ *ᵥ b` is the
global minimizer of `α ↦ αᵀ MR α - 2 * bᵀ α`. -/
theorem ls_quadratic_minimizer {MR : Matrix ι ι ℝ} (hR : MR.PosDef) (b α : ι → ℝ) :
    dotProduct (MR⁻¹ *ᵥ b) (MR *ᵥ (MR⁻¹ *ᵥ b)) - 2 * dotProduct b (MR⁻¹ *ᵥ b) ≤
      dotProduct α (MR *ᵥ α) - 2 * dotProduct b α := by
  set αStar := MR⁻¹ *ᵥ b
  have hMRαStar : MR *ᵥ αStar = b := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (posDef_isUnit_det hR), one_mulVec]
  have hcross : dotProduct αStar (MR *ᵥ α) = dotProduct α b := by
    rw [dotProduct_mulVec_symm hR.isHermitian, hMRαStar]
  have hquad : 0 ≤ dotProduct (α - αStar) (MR *ᵥ (α - αStar)) := by
    simpa only [star_trivial] using
      (posSemidef_iff_dotProduct_mulVec.mp hR.posSemidef).2 (α - αStar)
  have hexpand : dotProduct (α - αStar) (MR *ᵥ (α - αStar)) =
      (dotProduct α (MR *ᵥ α) - 2 * dotProduct b α) -
        (dotProduct αStar (MR *ᵥ αStar) - 2 * dotProduct b αStar) := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hcross, hMRαStar]
    rw [dotProduct_comm α b, dotProduct_comm αStar b]
    ring
  linarith

end Approximators

/-! ### 4. Concrete Non-Vacuity and Sharpness Witness (`Fin 2`) -/

section Witnesses

/-- Concrete `2 × 2` symmetric positive-definite pencil witness with
`ML = diag(1, 3)` and `MR = diag(1, 1)` verifying non-vacuous simultaneous diagonalization,
Lebesgue quadrature mass conservation, and positive `rnApprox` range bounds. -/
theorem rnSpectral_finTwo_witness :
    ∃ (ML MR : Matrix (Fin 2) (Fin 2) ℝ) (hL : ML.IsHermitian) (hR : MR.PosDef),
      (∑ i : Fin 2, lebesgueWeight hL hR (fun _ ↦ 1) i = 2) ∧
      (∑ i : Fin 2, pencilEigenvalues hL hR i * lebesgueWeight hL hR (fun _ ↦ 1) i = 4) ∧
      (∀ x : ℝ, 1 ≤ rnApprox ML MR (fun i t ↦ t ^ (i : ℕ)) x ∧
        rnApprox ML MR (fun i t ↦ t ^ (i : ℕ)) x ≤ 3) := by
  let ML : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
  let MR : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hL : ML.IsHermitian :=
    isHermitian_diagonal_of_self_adjoint ![1, 3] (by ext i; fin_cases i <;> rfl)
  have hR : MR.PosDef := PosDef.one
  refine ⟨ML, MR, hL, hR, ?_, ?_, ?_⟩
  · rw [sum_lebesgueWeight]
    simp [MR, dotProduct]
  · rw [sum_pencilEigenvalues_mul_lebesgueWeight]
    simp [ML, dotProduct, mulVec_diagonal, Fin.sum_univ_two]
    norm_num
  · intro x
    have hx : ∃ i : Fin 2, x ^ (i : ℕ) ≠ 0 := ⟨0, by simp⟩
    constructor
    · refine le_rnApprox_of_loewner hR (fun v ↦ ?_) (fun i t ↦ t ^ (i : ℕ)) hx
      simp [ML, MR, dotProduct, mulVec_diagonal, Fin.sum_univ_two]
      nlinarith
    · refine rnApprox_le_of_loewner hR (fun v ↦ ?_) (fun i t ↦ t ^ (i : ℕ)) hx
      simp [ML, MR, dotProduct, mulVec_diagonal, Fin.sum_univ_two]
      nlinarith

end Witnesses

end Matrix
