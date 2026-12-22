module

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Probability.Distributions.MatrixNormal.PDF

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Matrix-Normal Covariance Maximum Likelihood Estimation and Kronecker Calibration

This module develops Fréchet calculus on the cone of real symmetric positive-definite matrices,
global maximum likelihood optimality and uniqueness for the matrix-normal row-covariance estimator,
singularity-induced unboundedness of the likelihood, and exact Kronecker chi-squared calibration:

1. **Matrix Fréchet calculus**: derivatives of matrix inversion `X ↦ X⁻¹`, log-determinant
   `X ↦ log det X`, trace-inverse `X ↦ tr(X⁻¹ S)`, and the negative log-likelihood objective
   `matrixNormalNegLogObj N S U = N * log det U + tr(U⁻¹ S)`, together with the first-order
   stationarity characterization `fderiv ℝ (matrixNormalNegLogObj N S) U = 0 ↔ U = N⁻¹ • S`.
2. **Global information inequality and boundary unboundedness**: the spectral inequality
   `card ι + log det S ≤ log det U + tr(U⁻¹ S)` for positive-definite `U, S` with equality if
   and only if `U = S`, global optimality and uniqueness of `N⁻¹ • S` for `matrixNormalNegLogObj`,
   and unboundedness of `-matrixNormalNegLogObj N S` on `{U | U.PosDef}` whenever `S` is positive
   semidefinite but not positive definite.
3. **Multi-sample matrix-normal scatter, MLE, and Kronecker calibration**: pooled scatter
   `matrixNormalScatter`, total sample size `matrixNormalSampleSize`, closed-form covariance MLE
   `matrixNormalCovMLE`, multi-sample log-likelihood `matrixNormalMultiLogLik`, spanning
   characterization `posDef_matrixNormalScatter_iff`, global maximality and uniqueness over the
   positive-definite cone, and exact `chiSquaredMeasure (Fintype.card ι * Fintype.card κ)` law of
   the Kronecker Mahalanobis trace `tr(U⁻¹ (X - M) V⁻¹ (X - M)ᵀ)`.
4. **Two-dimensional witnesses**: concrete `Fin 2` positive witness (two orthogonal rank-1
   observations spanning `ℝ²` with unique positive-definite MLE) and negative witness (a single
   rank-1 observation yielding singular scatter and an unbounded log-likelihood).

## Main declarations

* `ProbabilityTheory.traceMulCLM`, `ProbabilityTheory.hasFDerivAt_matrix_inv`,
  `ProbabilityTheory.fderiv_matrix_inv_apply`, `ProbabilityTheory.hasFDerivAt_log_det_posDef`,
  `ProbabilityTheory.fderiv_log_det_posDef_apply`, `ProbabilityTheory.hasFDerivAt_trace_inv_mul`,
  `ProbabilityTheory.fderiv_trace_inv_mul_apply`.
* `ProbabilityTheory.matrixNormalNegLogObj`,
  `ProbabilityTheory.hasFDerivAt_matrixNormalNegLogObj`,
  `ProbabilityTheory.fderiv_matrixNormalNegLogObj_apply`,
  `ProbabilityTheory.fderiv_matrixNormalNegLogObj_eq_zero_iff`.
* `ProbabilityTheory.card_add_log_det_le_log_det_add_trace_inv_mul`,
  `ProbabilityTheory.trace_inv_mul_add_log_det_eq_iff`,
  `ProbabilityTheory.posDef_inv_smul_of_posDef`, `ProbabilityTheory.matrixNormalNegLogObj_le`,
  `ProbabilityTheory.matrixNormalNegLogObj_eq_iff`,
  `ProbabilityTheory.not_bddAbove_neg_matrixNormalNegLogObj_of_not_posDef`.
* `ProbabilityTheory.matrixNormalScatter`, `ProbabilityTheory.matrixNormalSampleSize`,
  `ProbabilityTheory.matrixNormalCovMLE`, `ProbabilityTheory.matrixNormalMultiLogLik`,
  `ProbabilityTheory.posSemidef_matrixNormalScatter`,
  `ProbabilityTheory.posSemidef_matrixNormalCovMLE`,
  `ProbabilityTheory.posDef_matrixNormalScatter_iff`,
  `ProbabilityTheory.posDef_matrixNormalCovMLE`,
  `ProbabilityTheory.matrixNormalMultiLogLik_eq_of_posDef`,
  `ProbabilityTheory.isGlobalMaxOn_matrixNormalMultiLogLik`,
  `ProbabilityTheory.eq_matrixNormalCovMLE_of_isMaxOn`,
  `ProbabilityTheory.matrixNormalMultiLogLik_lt_of_ne`.
* `ProbabilityTheory.map_trace_inv_mul_matrixNormalMeasure`,
  `ProbabilityTheory.hasLaw_trace_inv_mul_matrixNormal`.
* `ProbabilityTheory.exists_fin2_matrixNormalCovMLE_witness`,
  `ProbabilityTheory.exists_fin2_singular_scatter_unbounded_logLik_witness`.

## References

* Tianhao Zhang, Zhecheng Sheng, Zhexiao Lin, Chen Jiang, Dongyeop Kang, *BBScoreV2: Learning
  Time-Evolution and Latent Alignment from Stochastic Representation*, arXiv:2405.17764 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability WithLp
open scoped Kronecker Matrix Matrix.Norms.Operator MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Fréchet Calculus for Matrix Inversion, Log-Determinant, and Trace-Inverse -/

section MatrixFDeriv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The continuous linear functional `H ↦ (M * H).trace` on `Matrix ι ι ℝ`. -/
def traceMulCLM (M : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  (⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
    (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) M)

/-- Pointwise evaluation of `traceMulCLM`. -/
@[simp, grind =]
theorem traceMulCLM_apply (M H : Matrix ι ι ℝ) : traceMulCLM M H = (M * H).trace := rfl

/-- The Fréchet derivative of matrix inversion `X ↦ X⁻¹` at an invertible matrix `A`
(`IsUnit A.det`) is `H ↦ -(A⁻¹ * H * A⁻¹)`. -/
theorem hasFDerivAt_matrix_inv {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ X⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) A⁻¹ A⁻¹) A := by
  let u : (Matrix ι ι ℝ)ˣ := (A.isUnit_iff_isUnit_det.mpr hA).unit
  have huA : (u : Matrix ι ι ℝ) = A := IsUnit.unit_spec _
  have huinv : ((u⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) = A⁻¹ := by
    rw [Matrix.coe_units_inv, huA]
  have hfun : (fun X : Matrix ι ι ℝ ↦ X⁻¹) = Ring.inverse :=
    funext fun X ↦ Matrix.nonsing_inv_eq_ringInverse X
  rw [hfun]
  simpa only [huA, huinv] using hasFDerivAt_ringInverse (𝕜 := ℝ) u

/-- Pointwise evaluation of the Fréchet derivative of matrix inversion at an invertible matrix. -/
theorem fderiv_matrix_inv_apply {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (H : Matrix ι ι ℝ) :
    fderiv ℝ (fun X : Matrix ι ι ℝ ↦ X⁻¹) A H = -(A⁻¹ * H * A⁻¹) :=
  congrArg (fun L : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ ↦ L H) (hasFDerivAt_matrix_inv hA).fderiv

/-- At a positive-definite matrix `A`, the Fréchet derivative of `X ↦ Real.log X.det` is
`H ↦ (A⁻¹ * H).trace`. -/
theorem hasFDerivAt_log_det_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ Real.log X.det) (traceMulCLM A⁻¹) A := by
  have hdet_ne : A.det ≠ 0 := hA.det_pos.ne'
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_ne
  have hlog : HasFDerivAt (fun X : Matrix ι ι ℝ ↦ Real.log X.det)
      (A.det⁻¹ • (A.det • traceMulCLM A⁻¹)) A :=
    (Matrix.hasFDerivAt_det hunit).log hdet_ne
  rwa [inv_smul_smul₀ hdet_ne] at hlog

/-- Pointwise evaluation of the Fréchet derivative of `X ↦ Real.log X.det` at a positive-definite
matrix `A`. -/
theorem fderiv_log_det_posDef_apply {A : Matrix ι ι ℝ} (hA : A.PosDef) (H : Matrix ι ι ℝ) :
    fderiv ℝ (fun X : Matrix ι ι ℝ ↦ Real.log X.det) A H = (A⁻¹ * H).trace := by
  rw [(hasFDerivAt_log_det_posDef hA).fderiv]
  rfl

/-- At an invertible matrix `A` (`IsUnit A.det`), the Fréchet derivative of `X ↦ (X⁻¹ * S).trace`
is `H ↦ -(A⁻¹ * S * A⁻¹ * H).trace`. -/
theorem hasFDerivAt_trace_inv_mul {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (S : Matrix ι ι ℝ) :
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ (X⁻¹ * S).trace)
      (-traceMulCLM (A⁻¹ * S * A⁻¹)) A := by
  let L_mul : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)).flip S
  let L_tr : Matrix ι ι ℝ →L[ℝ] ℝ :=
    ⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩
  have hcomp : HasFDerivAt (fun X : Matrix ι ι ℝ ↦ (X⁻¹ * S).trace)
      ((L_tr.comp L_mul).comp (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) A⁻¹ A⁻¹)) A :=
    L_tr.hasFDerivAt.comp A (L_mul.hasFDerivAt.comp A (hasFDerivAt_matrix_inv hA))
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change (-(A⁻¹ * H * A⁻¹) * S).trace = -((A⁻¹ * S * A⁻¹) * H).trace
  rw [neg_mul, Matrix.trace_neg]
  congr 1
  calc
    (A⁻¹ * H * A⁻¹ * S).trace = ((A⁻¹ * H) * (A⁻¹ * S)).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((A⁻¹ * S) * (A⁻¹ * H)).trace := Matrix.trace_mul_comm _ _
    _ = (A⁻¹ * S * A⁻¹ * H).trace := by
      simp only [Matrix.mul_assoc]

/-- Pointwise evaluation of the Fréchet derivative of `X ↦ (X⁻¹ * S).trace` at an invertible
matrix `A`. -/
theorem fderiv_trace_inv_mul_apply {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (S H : Matrix ι ι ℝ) :
    fderiv ℝ (fun X : Matrix ι ι ℝ ↦ (X⁻¹ * S).trace) A H = -(A⁻¹ * S * A⁻¹ * H).trace := by
  rw [(hasFDerivAt_trace_inv_mul hA S).fderiv]
  rfl

/-- The negative covariance log-likelihood objective `N * log det U + tr(U⁻¹ S)` (up to additive
constants) for effective sample size `N : ℝ` and scatter matrix `S : Matrix ι ι ℝ`. -/
def matrixNormalNegLogObj (N : ℝ) (S U : Matrix ι ι ℝ) : ℝ :=
  N * Real.log U.det + (U⁻¹ * S).trace

/-- Unfolding lemma for `matrixNormalNegLogObj`. -/
@[simp, grind =]
theorem matrixNormalNegLogObj_def (N : ℝ) (S U : Matrix ι ι ℝ) :
    matrixNormalNegLogObj N S U = N * Real.log U.det + (U⁻¹ * S).trace := rfl

/-- At a positive-definite covariance matrix `U`, the Fréchet derivative of
`matrixNormalNegLogObj N S` is `H ↦ ((N • U⁻¹ - U⁻¹ * S * U⁻¹) * H).trace`. -/
theorem hasFDerivAt_matrixNormalNegLogObj (N : ℝ) (S : Matrix ι ι ℝ)
    {U : Matrix ι ι ℝ} (hU : U.PosDef) :
    HasFDerivAt (matrixNormalNegLogObj N S)
      (traceMulCLM (N • U⁻¹ - U⁻¹ * S * U⁻¹)) U := by
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr hU.det_pos.ne'
  have h1 := (hasFDerivAt_log_det_posDef hU).const_mul N
  have h2 := hasFDerivAt_trace_inv_mul hunit S
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change N * (U⁻¹ * H).trace + -(U⁻¹ * S * U⁻¹ * H).trace =
    ((N • U⁻¹ - U⁻¹ * S * U⁻¹) * H).trace
  rw [sub_mul, smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_eq_add_neg]

/-- Pointwise evaluation of the Fréchet derivative of `matrixNormalNegLogObj N S` at a
positive-definite matrix `U`. -/
theorem fderiv_matrixNormalNegLogObj_apply (N : ℝ) (S : Matrix ι ι ℝ)
    {U : Matrix ι ι ℝ} (hU : U.PosDef) (H : Matrix ι ι ℝ) :
    fderiv ℝ (matrixNormalNegLogObj N S) U H = ((N • U⁻¹ - U⁻¹ * S * U⁻¹) * H).trace := by
  rw [(hasFDerivAt_matrixNormalNegLogObj N S hU).fderiv]
  rfl

/-- **First-order stationarity of the matrix-normal covariance log-likelihood**: for `0 < N` and
positive-definite `U`, `fderiv ℝ (matrixNormalNegLogObj N S) U = 0` holds if and only if
`U = N⁻¹ • S`. -/
theorem fderiv_matrixNormalNegLogObj_eq_zero_iff {N : ℝ} (hN : 0 < N) (S : Matrix ι ι ℝ)
    {U : Matrix ι ι ℝ} (hU : U.PosDef) :
    fderiv ℝ (matrixNormalNegLogObj N S) U = 0 ↔ U = N⁻¹ • S := by
  have hu : IsUnit U.det := isUnit_iff_ne_zero.mpr hU.det_pos.ne'
  rw [(hasFDerivAt_matrixNormalNegLogObj N S hU).fderiv]
  set M : Matrix ι ι ℝ := N • U⁻¹ - U⁻¹ * S * U⁻¹
  constructor
  · intro hzero
    have htr : (M * Mᴴ).trace = 0 := by
      have heval := congrArg (fun f : Matrix ι ι ℝ →L[ℝ] ℝ ↦ f Mᵀ) hzero
      change (M * Mᵀ).trace = 0 at heval
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using heval
    have hM0 : M = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp htr
    have hinv_eq : N • U⁻¹ = U⁻¹ * S * U⁻¹ := sub_eq_zero.mp hM0
    have hmul : U * (N • U⁻¹) * U = U * (U⁻¹ * S * U⁻¹) * U := by
      rw [hinv_eq]
    have hlhs : U * (N • U⁻¹) * U = N • U := by
      rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_nonsing_inv U hu, Matrix.one_mul]
    have hrhs : U * (U⁻¹ * S * U⁻¹) * U = S := by
      calc
        U * (U⁻¹ * S * U⁻¹) * U = (U * U⁻¹) * S * (U⁻¹ * U) := by
          simp only [Matrix.mul_assoc]
        _ = S := by
          rw [Matrix.mul_nonsing_inv U hu, Matrix.nonsing_inv_mul U hu,
            Matrix.one_mul, Matrix.mul_one]
    have hNU : N • U = S := hlhs.symm.trans (hmul.trans hrhs)
    rw [← hNU, inv_smul_smul₀ hN.ne']
  · intro hU_eq
    have hS : S = N • U := by rw [hU_eq, smul_inv_smul₀ hN.ne']
    have hM0 : M = 0 := by
      simp only [M]
      conv_lhs => rhs; rw [hS]
      rw [mul_smul_comm, smul_mul_assoc, Matrix.nonsing_inv_mul U hu, Matrix.one_mul, sub_self]
    rw [hM0]
    exact ContinuousLinearMap.ext fun H ↦ by simp

end MatrixFDeriv

/-! ### 2. Global Information Inequality, Optimality, and Singularity Unboundedness -/

section InformationInequality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma card_add_log_det_le_aux {U S : Matrix ι ι ℝ} (hU : U.PosDef) (hS : S.PosDef) :
    (Fintype.card ι : ℝ) + Real.log S.det ≤ Real.log U.det + (U⁻¹ * S).trace ∧
      (Real.log U.det + (U⁻¹ * S).trace = (Fintype.card ι : ℝ) + Real.log S.det → U = S) := by
  let R : Matrix ι ι ℝ := CFC.sqrt S
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR : R.PosDef := by
    have hpsd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
    refine hpsd.posDef_iff_det_ne_zero.mpr fun h ↦ ?_
    have hp := hS.det_pos
    rw [← hR_sq, Matrix.det_mul, h, mul_zero] at hp
    exact lt_irrefl 0 hp
  let M : Matrix ι ι ℝ := R * U⁻¹ * R
  have hM : M.PosDef := by
    have hconj : (Rᴴ * U⁻¹ * R).PosDef :=
      hU.inv.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hR.isUnit)
    simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial, hR.isHermitian.isSymm.eq]
      using hconj
  let lam : ι → ℝ := hM.isHermitian.eigenvalues
  have hlam_pos : ∀ j, 0 < lam j := fun j ↦ hM.eigenvalues_pos j
  have hM_tr : M.trace = ∑ j, lam j := by
    simpa [lam] using hM.isHermitian.trace_eq_sum_eigenvalues
  have hM_det : M.det = ∏ j, lam j := by
    simpa [lam] using hM.isHermitian.det_eq_prod_eigenvalues
  have hlog_M_det : Real.log M.det = ∑ j, Real.log (lam j) := by
    rw [hM_det, Real.log_prod fun j _ ↦ (hlam_pos j).ne']
  have htr_eq : M.trace = (U⁻¹ * S).trace := by
    calc
      M.trace = (R * U⁻¹ * R).trace := rfl
      _ = (R * R * U⁻¹).trace := Matrix.trace_mul_cycle R U⁻¹ R
      _ = (S * U⁻¹).trace := by rw [hR_sq]
      _ = (U⁻¹ * S).trace := Matrix.trace_mul_comm S U⁻¹
  have hdet_eq : M.det = S.det * U.det⁻¹ := by
    calc
      M.det = (R * U⁻¹ * R).det := rfl
      _ = R.det * U⁻¹.det * R.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (R * R).det * U⁻¹.det := by rw [Matrix.det_mul]; ring
      _ = S.det * U.det⁻¹ := by rw [hR_sq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hlog_det_eq : Real.log M.det = Real.log S.det - Real.log U.det := by
    rw [hdet_eq, Real.log_mul hS.det_pos.ne' (inv_ne_zero hU.det_pos.ne'), Real.log_inv,
      sub_eq_add_neg]
  have hterm : ∀ j ∈ (Finset.univ : Finset ι), Real.log (lam j) ≤ lam j - 1 :=
    fun j _ ↦ Real.log_le_sub_one_of_pos (hlam_pos j)
  have hsum_le : ∑ j, Real.log (lam j) ≤ ∑ j, (lam j - 1) := Finset.sum_le_sum hterm
  have hsum_sub : ∑ j, (lam j - 1) = (∑ j, lam j) - (Fintype.card ι : ℝ) := by
    simp [Finset.sum_sub_distrib]
  have hineq : (Fintype.card ι : ℝ) + Real.log S.det ≤ Real.log U.det + (U⁻¹ * S).trace := by
    linarith [hlog_M_det, hlog_det_eq, hM_tr, htr_eq, hsum_le, hsum_sub]
  refine ⟨hineq, fun heq ↦ ?_⟩
  have hsum_eq : ∑ j, Real.log (lam j) = ∑ j, (lam j - 1) := by
    linarith [hlog_M_det, hlog_det_eq, hM_tr, htr_eq, hsum_sub, heq]
  have hpoint : ∀ j ∈ (Finset.univ : Finset ι), Real.log (lam j) = lam j - 1 :=
    (Finset.sum_eq_sum_iff_of_le hterm).mp hsum_eq
  have hlam_one : ∀ j, lam j = 1 := by
    intro j
    by_contra hj
    exact lt_irrefl _ ((Real.log_lt_sub_one_of_pos (hlam_pos j) hj).trans_eq
      (hpoint j (Finset.mem_univ j)).symm)
  have hM_one : M = 1 := by
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ lam) : Matrix ι ι ℝ) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hlam_one i]
      · simp [hij]
    conv_lhs => rw [hM.isHermitian.spectral_theorem]
    change Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hM.isHermitian.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ lam)) = 1
    rw [hdiag, map_one]
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hUinv : U⁻¹ = S⁻¹ := by
    calc
      U⁻¹ = (R⁻¹ * R) * U⁻¹ * (R * R⁻¹) := by
        rw [Matrix.nonsing_inv_mul R hR_unit, Matrix.mul_nonsing_inv R hR_unit,
          Matrix.one_mul, Matrix.mul_one]
      _ = R⁻¹ * M * R⁻¹ := by
        simp only [M, Matrix.mul_assoc]
      _ = R⁻¹ * R⁻¹ := by rw [hM_one, Matrix.mul_one]
      _ = (R * R)⁻¹ := (Matrix.mul_inv_rev R R).symm
      _ = S⁻¹ := by rw [hR_sq]
  have hU_unit : IsUnit U := hU.isUnit
  have hS_unit : IsUnit S := hS.isUnit
  let _ := hU_unit.invertible
  let _ := hS_unit.invertible
  rw [← Matrix.inv_inv_of_invertible U, hUinv, Matrix.inv_inv_of_invertible S]

/-- **Matrix log-determinant information inequality**: for any positive-definite matrices
`U, S : Matrix ι ι ℝ`, `Fintype.card ι + Real.log S.det ≤ Real.log U.det + (U⁻¹ * S).trace`. -/
theorem card_add_log_det_le_log_det_add_trace_inv_mul {U S : Matrix ι ι ℝ}
    (hU : U.PosDef) (hS : S.PosDef) :
    (Fintype.card ι : ℝ) + Real.log S.det ≤ Real.log U.det + (U⁻¹ * S).trace :=
  (card_add_log_det_le_aux hU hS).1

/-- **Equality case of the matrix log-determinant information inequality**: for positive-definite
`U, S : Matrix ι ι ℝ`, `Real.log U.det + (U⁻¹ * S).trace = Fintype.card ι + Real.log S.det`
holds if and only if `U = S`. -/
theorem trace_inv_mul_add_log_det_eq_iff {U S : Matrix ι ι ℝ}
    (hU : U.PosDef) (hS : S.PosDef) :
    Real.log U.det + (U⁻¹ * S).trace = (Fintype.card ι : ℝ) + Real.log S.det ↔ U = S := by
  refine ⟨(card_add_log_det_le_aux hU hS).2, fun h ↦ ?_⟩
  subst h
  rw [Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU.det_pos.ne'), Matrix.trace_one,
    add_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- Positive scalar rescaling `N⁻¹ • S` (`0 < N`) preserves positive definiteness. -/
theorem posDef_inv_smul_of_posDef {N : ℝ} {S : Matrix ι ι ℝ} (hN : 0 < N) (hS : S.PosDef) :
    (N⁻¹ • S).PosDef :=
  hS.smul (inv_pos.mpr hN)

private lemma matrixNormalNegLogObj_sub_eq {N : ℝ} {S U : Matrix ι ι ℝ}
    (hN : 0 < N) (hS : S.PosDef) :
    matrixNormalNegLogObj N S U - matrixNormalNegLogObj N S (N⁻¹ • S) =
      N * ((Real.log U.det + (U⁻¹ * (N⁻¹ • S)).trace) -
        ((Fintype.card ι : ℝ) + Real.log (N⁻¹ • S).det)) := by
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hinv_smul : (N⁻¹ • S)⁻¹ = N • S⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hN.ne',
      one_smul, Matrix.mul_nonsing_inv S hS_unit]
  have htr_hat : ((N⁻¹ • S)⁻¹ * S).trace = N * (Fintype.card ι : ℝ) := by
    rw [hinv_smul, smul_mul_assoc, Matrix.nonsing_inv_mul S hS_unit,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have htr_U : N * (U⁻¹ * (N⁻¹ • S)).trace = (U⁻¹ * S).trace := by
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hN.ne', one_mul]
  simp only [matrixNormalNegLogObj_def, htr_hat]
  linarith [htr_U]

/-- **Global optimality of the covariance MLE**: for `0 < N` and positive-definite `U, S`,
`N⁻¹ • S` globally minimizes `matrixNormalNegLogObj N S` over all positive-definite matrices. -/
theorem matrixNormalNegLogObj_le {N : ℝ} {S U : Matrix ι ι ℝ}
    (hN : 0 < N) (hU : U.PosDef) (hS : S.PosDef) :
    matrixNormalNegLogObj N S (N⁻¹ • S) ≤ matrixNormalNegLogObj N S U := by
  have hineq := card_add_log_det_le_log_det_add_trace_inv_mul hU (posDef_inv_smul_of_posDef hN hS)
  have hdiff := matrixNormalNegLogObj_sub_eq hN hS (U := U)
  have hprod : 0 ≤ N * ((Real.log U.det + (U⁻¹ * (N⁻¹ • S)).trace) -
      ((Fintype.card ι : ℝ) + Real.log (N⁻¹ • S).det)) :=
    mul_nonneg hN.le (sub_nonneg.mpr hineq)
  linarith

/-- **Uniqueness of the global minimizer of `matrixNormalNegLogObj`**: for `0 < N` and
positive-definite `U, S`, `matrixNormalNegLogObj N S U = matrixNormalNegLogObj N S (N⁻¹ • S)`
holds if and only if `U = N⁻¹ • S`. -/
theorem matrixNormalNegLogObj_eq_iff {N : ℝ} {S U : Matrix ι ι ℝ}
    (hN : 0 < N) (hU : U.PosDef) (hS : S.PosDef) :
    matrixNormalNegLogObj N S U = matrixNormalNegLogObj N S (N⁻¹ • S) ↔ U = N⁻¹ • S := by
  rw [← sub_eq_zero, matrixNormalNegLogObj_sub_eq hN hS, mul_eq_zero, or_iff_right hN.ne',
    sub_eq_zero, trace_inv_mul_add_log_det_eq_iff hU (posDef_inv_smul_of_posDef hN hS)]

/-- **Unboundedness of the covariance log-likelihood on singular scatter matrices**: if `S` is
positive semidefinite but not positive definite and `0 < N`, then `-matrixNormalNegLogObj N S`
is unbounded above on `{U : Matrix ι ι ℝ | U.PosDef}`. -/
theorem not_bddAbove_neg_matrixNormalNegLogObj_of_not_posDef {N : ℝ} {S : Matrix ι ι ℝ}
    (hN : 0 < N) (hS_psd : S.PosSemidef) (hS_not_pd : ¬ S.PosDef) (B : ℝ) :
    ∃ U : Matrix ι ι ℝ, U.PosDef ∧ B < -matrixNormalNegLogObj N S U := by
  have hnot_inj : ¬ Function.Injective S.mulVec := fun hinj ↦
    hS_not_pd (hS_psd.posDef_iff_mulVec_injective.mpr hinj)
  have hex_ker : ∃ v : ι → ℝ, v ≠ 0 ∧ S *ᵥ v = 0 := by
    by_contra! hall
    apply hnot_inj
    intro x y hxy
    have hsub : S *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    by_contra hxy_ne
    exact hall (x - y) (sub_ne_zero.mpr hxy_ne) hsub
  obtain ⟨v, hv_ne, hv_ker⟩ := hex_ker
  have hv_dot_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact mul_self_pos.mpr hi₀
  let r : ℝ := √(v ⬝ᵥ v)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_dot_pos
  have hr_sq : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hv_dot_pos.le
  let u : ι → ℝ := r⁻¹ • v
  have hu_dot : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← sq, inv_pow, ← hr_sq, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
  have hSu : S *ᵥ u = 0 := by
    simp only [u, Matrix.mulVec_smul, hv_ker, smul_zero]
  have huS : u ᵥ* S = 0 := by
    rw [← Matrix.mulVec_transpose, hS_psd.isHermitian.isSymm.eq, hSu]
  let P : Matrix ι ι ℝ := Matrix.vecMulVec u u
  have hP_symm : P.IsSymm := by
    ext i j
    simp [P, Matrix.vecMulVec_apply, mul_comm]
  have hP_herm : P.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hP_symm
  have hP_sq : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc
      ∑ k, u i * u k * (u k * u j) = u i * (∑ k, u k * u k) * u j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      _ = u i * (u ⬝ᵥ u) * u j := rfl
      _ = u i * u j := by rw [hu_dot, mul_one]
  have hPS : P * S = 0 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hrow : ∑ k, u k * S k j = (u ᵥ* S) j := rfl
    calc
      ∑ k, u i * u k * S k j = u i * ∑ k, u k * S k j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      _ = u i * (u ᵥ* S) j := by rw [hrow]
      _ = 0 := by rw [huS, Pi.zero_apply, mul_zero]
  have hP_tr : P.trace = 1 := by
    simpa [P, Matrix.trace, Matrix.vecMulVec_apply, dotProduct] using hu_dot
  -- Determine the eigenvalues of the rank-1 orthogonal projector `P`.
  have hP_eig_zero_or_one : ∀ j, hP_herm.eigenvalues j = 0 ∨ hP_herm.eigenvalues j = 1 := by
    intro j
    let ej := hP_herm.eigenvectorBasis j
    have hej_ne : (ej : ι → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr (hP_herm.eigenvectorBasis.orthonormal.ne_zero j)
    have heig : P *ᵥ (ej : ι → ℝ) = hP_herm.eigenvalues j • (ej : ι → ℝ) :=
      hP_herm.mulVec_eigenvectorBasis j
    have hsq_eig : (hP_herm.eigenvalues j * hP_herm.eigenvalues j) • (ej : ι → ℝ) =
        hP_herm.eigenvalues j • (ej : ι → ℝ) := by
      calc
        (hP_herm.eigenvalues j * hP_herm.eigenvalues j) • (ej : ι → ℝ)
            = hP_herm.eigenvalues j • (hP_herm.eigenvalues j • (ej : ι → ℝ)) := mul_smul _ _ _
        _ = hP_herm.eigenvalues j • (P *ᵥ (ej : ι → ℝ)) := by rw [← heig]
        _ = P *ᵥ (hP_herm.eigenvalues j • (ej : ι → ℝ)) := (Matrix.mulVec_smul _ _ _).symm
        _ = P *ᵥ (P *ᵥ (ej : ι → ℝ)) := by rw [← heig]
        _ = (P * P) *ᵥ (ej : ι → ℝ) := Matrix.mulVec_mulVec _ _ _
        _ = P *ᵥ (ej : ι → ℝ) := by rw [hP_sq]
        _ = hP_herm.eigenvalues j • (ej : ι → ℝ) := heig
    have hsub0 : (hP_herm.eigenvalues j * hP_herm.eigenvalues j - hP_herm.eigenvalues j) •
        (ej : ι → ℝ) = 0 := by
      rw [sub_smul, hsq_eig, sub_self]
    have hscalar : hP_herm.eigenvalues j * hP_herm.eigenvalues j - hP_herm.eigenvalues j = 0 :=
      (smul_eq_zero.mp hsub0).resolve_right hej_ne
    have hfac : hP_herm.eigenvalues j * (hP_herm.eigenvalues j - 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hP_eig_nonneg : ∀ j, 0 ≤ hP_herm.eigenvalues j := by
    intro j
    rcases hP_eig_zero_or_one j with h0 | h1
    · rw [h0]
    · rw [h1]; exact zero_le_one
  have hP_eig_sum : ∑ j, hP_herm.eigenvalues j = 1 := by
    have htr := hP_herm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    linarith [hP_tr]
  have hex_j0 : ∃ j₀ : ι, hP_herm.eigenvalues j₀ = 1 := by
    by_contra! hall
    have hall0 : ∀ j, hP_herm.eigenvalues j = 0 :=
      fun j ↦ (hP_eig_zero_or_one j).resolve_right (hall j)
    simp [hall0] at hP_eig_sum
  obtain ⟨j₀, hj₀⟩ := hex_j0
  have heig_ite : ∀ j, hP_herm.eigenvalues j = if j = j₀ then 1 else 0 := by
    intro j
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      simp [hj₀]
    · rw [ite_eq_right hjj₀]
      rcases hP_eig_zero_or_one j with h0 | h1
      · exact h0
      · exfalso
        have hpair : hP_herm.eigenvalues j₀ + hP_herm.eigenvalues j ≤ ∑ k, hP_herm.eigenvalues k :=
          Finset.add_le_sum (fun k _ ↦ hP_eig_nonneg k) (Finset.mem_univ j₀) (Finset.mem_univ j)
            (Ne.symm hjj₀)
        linarith [hj₀, h1, hP_eig_sum]
  -- Choose `δ ∈ (0, 1)` small enough so `-N * log δ - tr S > B`.
  let δ : ℝ := min (1 / 2 : ℝ) (Real.exp (-(max B 0 + S.trace + 1) / N))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let U : Matrix ι ι ℝ := 1 - (1 - δ) • P
  have hU_pd : U.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact Matrix.isSymm_one.sub (hP_symm.smul (1 - δ))
    · simp only [star_trivial]
      have hx_pos : 0 < x ⬝ᵥ x := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
        refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        exact mul_self_pos.mpr hi₀
      have hPx : x ⬝ᵥ P *ᵥ x = (u ⬝ᵥ x) ^ 2 := by
        simp only [P, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
        calc
          ∑ i, x i * ∑ j, u i * u j * x j = (∑ i, u i * x i) * ∑ j, u j * x j := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          _ = (u ⬝ᵥ x) ^ 2 := (sq _).symm
      have hbessel : 0 ≤ x ⬝ᵥ x - (u ⬝ᵥ x) ^ 2 := by
        have hproj : 0 ≤ (x - (u ⬝ᵥ x) • u) ⬝ᵥ (x - (u ⬝ᵥ x) • u) :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        have hexp : (x - (u ⬝ᵥ x) • u) ⬝ᵥ (x - (u ⬝ᵥ x) • u) = x ⬝ᵥ x - (u ⬝ᵥ x) ^ 2 := by
          simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, hu_dot, mul_one]
          rw [dotProduct_comm x u]
          ring
        linarith
      have hquad : x ⬝ᵥ U *ᵥ x = δ * (x ⬝ᵥ x) + (1 - δ) * (x ⬝ᵥ x - (u ⬝ᵥ x) ^ 2) := by
        simp only [U, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, hPx]
        ring
      rw [hquad]
      exact add_pos_of_pos_of_nonneg (mul_pos hδ_pos hx_pos)
        (mul_nonneg (sub_nonneg.mpr hδ_lt_one.le) hbessel)
  have hU_inv : U⁻¹ = 1 + (δ⁻¹ - 1) • P := by
    apply Matrix.inv_eq_right_inv
    have hcoeff : (δ⁻¹ - 1) - (1 - δ) - (1 - δ) * (δ⁻¹ - 1) = 0 := by
      field_simp [hδ_pos.ne']
      ring
    calc
      U * (1 + (δ⁻¹ - 1) • P)
          = 1 + ((δ⁻¹ - 1) - (1 - δ) - (1 - δ) * (δ⁻¹ - 1)) • P := by
            simp only [U, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
              smul_mul_assoc, mul_smul_comm, hP_sq]
            module
      _ = 1 := by rw [hcoeff, zero_smul, add_zero]
  have hU_inv_S : U⁻¹ * S = S := by
    rw [hU_inv, Matrix.add_mul, Matrix.one_mul, smul_mul_assoc, hPS, smul_zero, add_zero]
  have hU_det : U.det = δ := by
    have hdet := hP_herm.det_one_sub_smul (1 - δ)
    simp only [RCLike.ofReal_real_eq_id, id_eq, heig_ite] at hdet
    change U.det = δ
    rw [hdet]
    have hprod : ∏ j : ι, (1 - (1 - δ) * (if j = j₀ then (1 : ℝ) else 0)) =
        ∏ j : ι, (if j = j₀ then δ else (1 : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hprod, Finset.prod_ite_eq' Finset.univ j₀]
    simp
  have hlog_le : Real.log δ ≤ -(max B 0 + S.trace + 1) / N := by
    calc
      Real.log δ ≤ Real.log (Real.exp (-(max B 0 + S.trace + 1) / N)) :=
        Real.log_le_log hδ_pos (min_le_right _ _)
      _ = -(max B 0 + S.trace + 1) / N := Real.log_exp _
  have hN_log_le : N * Real.log δ ≤ -(max B 0 + S.trace + 1) := by
    have hm := mul_le_mul_of_nonneg_left hlog_le hN.le
    rwa [mul_div_cancel₀ _ hN.ne'] at hm
  refine ⟨U, hU_pd, ?_⟩
  rw [matrixNormalNegLogObj_def, hU_det, hU_inv_S]
  linarith [le_max_left B 0]

end InformationInequality

/-! ### 3. Multi-Sample Matrix-Normal Scatter, Log-Likelihood, MLE, and Calibration -/

section MultiSampleMLE

variable {I ι : Type*} [Fintype I] {κ : I → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- Pooled row-covariance scatter matrix `∑ i, (X i - M i) * (V i)⁻¹ * (X i - M i)ᵀ` across a
finite family of matrix-normal observations. -/
def matrixNormalScatter (X M : ∀ i, Matrix ι (κ i) ℝ) (V : ∀ i, Matrix (κ i) (κ i) ℝ) :
    Matrix ι ι ℝ :=
  ∑ i, (X i - M i) * (V i)⁻¹ * (X i - M i)ᵀ

/-- Unfolding lemma for `matrixNormalScatter`. -/
@[simp, grind =]
theorem matrixNormalScatter_def (X M : ∀ i, Matrix ι (κ i) ℝ) (V : ∀ i, Matrix (κ i) (κ i) ℝ) :
    matrixNormalScatter X M V = ∑ i, (X i - M i) * (V i)⁻¹ * (X i - M i)ᵀ := rfl

/-- Total column sample size `∑ i, Fintype.card (κ i)` across a finite family of matrix-normal
observations. -/
def matrixNormalSampleSize (κ : I → Type*) [∀ i, Fintype (κ i)] : ℕ :=
  ∑ i, Fintype.card (κ i)

/-- Unfolding lemma for `matrixNormalSampleSize`. -/
@[simp, grind =]
theorem matrixNormalSampleSize_def (κ : I → Type*) [∀ i, Fintype (κ i)] :
    matrixNormalSampleSize κ = ∑ i, Fintype.card (κ i) := rfl

/-- Closed-form maximum likelihood estimator `N⁻¹ • matrixNormalScatter X M V` for the common
row covariance matrix of independent matrix-normal observations with known means and column
covariances. -/
def matrixNormalCovMLE (X M : ∀ i, Matrix ι (κ i) ℝ) (V : ∀ i, Matrix (κ i) (κ i) ℝ) :
    Matrix ι ι ℝ :=
  ((matrixNormalSampleSize κ : ℝ))⁻¹ • matrixNormalScatter X M V

/-- Unfolding lemma for `matrixNormalCovMLE`. -/
@[simp, grind =]
theorem matrixNormalCovMLE_def (X M : ∀ i, Matrix ι (κ i) ℝ) (V : ∀ i, Matrix (κ i) (κ i) ℝ) :
    matrixNormalCovMLE X M V =
      ((matrixNormalSampleSize κ : ℝ))⁻¹ • matrixNormalScatter X M V := rfl

/-- The pooled scatter matrix `matrixNormalScatter X M V` is positive semidefinite whenever every
column covariance matrix `V i` is positive semidefinite. -/
theorem posSemidef_matrixNormalScatter [Finite ι] (X M : ∀ i, Matrix ι (κ i) ℝ)
    (V : ∀ i, Matrix (κ i) (κ i) ℝ) (hV : ∀ i, (V i).PosSemidef) :
    (matrixNormalScatter X M V).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hV i).inv.mul_mul_conjTranspose_same (X i - M i)

/-- The covariance MLE `matrixNormalCovMLE X M V` is always positive semidefinite whenever every
column covariance matrix `V i` is positive semidefinite. -/
theorem posSemidef_matrixNormalCovMLE [Finite ι] (X M : ∀ i, Matrix ι (κ i) ℝ)
    (V : ∀ i, Matrix (κ i) (κ i) ℝ) (hV : ∀ i, (V i).PosSemidef) :
    (matrixNormalCovMLE X M V).PosSemidef :=
  (posSemidef_matrixNormalScatter X M V hV).smul
    (inv_nonneg.mpr (Nat.cast_nonneg (matrixNormalSampleSize κ)))

/-- **Spanning characterization of positive-definite scatter**: when every `V i` is positive
definite, `matrixNormalScatter X M V` is positive definite if and only if no nonzero vector `v`
annihilates all centered observation columns `(X i - M i)ᵀ *ᵥ v`. -/
theorem posDef_matrixNormalScatter_iff [Fintype ι] (X M : ∀ i, Matrix ι (κ i) ℝ)
    (V : ∀ i, Matrix (κ i) (κ i) ℝ) (hV : ∀ i, (V i).PosDef) :
    (matrixNormalScatter X M V).PosDef ↔
      ∀ v : ι → ℝ, (∀ i j, ∑ k, v k * (X i - M i) k j = 0) → v = 0 := by
  have hS_psd : (matrixNormalScatter X M V).PosSemidef :=
    posSemidef_matrixNormalScatter X M V fun i ↦ (hV i).posSemidef
  have hquad (v : ι → ℝ) :
      v ⬝ᵥ matrixNormalScatter X M V *ᵥ v =
        ∑ i, ((X i - M i)ᵀ *ᵥ v) ⬝ᵥ (V i)⁻¹ *ᵥ ((X i - M i)ᵀ *ᵥ v) := by
    simp only [matrixNormalScatter_def, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      v ⬝ᵥ ((X i - M i) * (V i)⁻¹ * (X i - M i)ᵀ) *ᵥ v
          = v ⬝ᵥ ((X i - M i) * ((V i)⁻¹ * (X i - M i)ᵀ)) *ᵥ v := by
            rw [Matrix.mul_assoc]
      _ = v ⬝ᵥ ((X i - M i) *ᵥ (((V i)⁻¹ * (X i - M i)ᵀ) *ᵥ v)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = ((X i - M i)ᵀ *ᵥ v) ⬝ᵥ (((V i)⁻¹ * (X i - M i)ᵀ) *ᵥ v) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ((X i - M i)ᵀ *ᵥ v) ⬝ᵥ (V i)⁻¹ *ᵥ ((X i - M i)ᵀ *ᵥ v) := by
            rw [← Matrix.mulVec_mulVec]
  have hcol (v : ι → ℝ) (i : I) :
      (∀ j, ∑ k, v k * (X i - M i) k j = 0) ↔ (X i - M i)ᵀ *ᵥ v = 0 := by
    simp only [funext_iff, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    refine forall_congr' fun j ↦ ?_
    simp only [mul_comm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ v hv ↦ ?_, fun hspan ↦ ⟨hS_psd.isHermitian, fun v hv_ne ↦ ?_⟩⟩
  · by_contra hv_ne
    have hlt := hpos hv_ne
    simp only [star_trivial, hquad] at hlt
    have hzero : ∑ i, ((X i - M i)ᵀ *ᵥ v) ⬝ᵥ (V i)⁻¹ *ᵥ ((X i - M i)ᵀ *ᵥ v) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [(hcol v i).mp (hv i), Matrix.mulVec_zero, dotProduct_zero]
    linarith
  · simp only [star_trivial, hquad]
    have hex_i : ∃ i, (X i - M i)ᵀ *ᵥ v ≠ 0 := by
      by_contra! hall
      exact hv_ne (hspan v fun i ↦ (hcol v i).mpr (hall i))
    obtain ⟨i₀, hi₀⟩ := hex_i
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · simpa only [star_trivial] using (hV i).inv.posSemidef.dotProduct_mulVec_nonneg _
    · simpa only [star_trivial] using (hV i₀).inv.dotProduct_mulVec_pos hi₀

/-- When the pooled scatter matrix is positive definite and the total sample size is positive,
`matrixNormalCovMLE X M V` is strictly positive definite. -/
theorem posDef_matrixNormalCovMLE {X M : ∀ i, Matrix ι (κ i) ℝ}
    {V : ∀ i, Matrix (κ i) (κ i) ℝ} (hS : (matrixNormalScatter X M V).PosDef)
    (hN : 0 < matrixNormalSampleSize κ) :
    (matrixNormalCovMLE X M V).PosDef :=
  hS.smul (inv_pos.mpr (Nat.cast_pos.mpr hN))

section LogLikAndOptimality

variable [Fintype ι] [DecidableEq ι]

/-- Joint log-likelihood `∑ i, log (matrixNormalPDFReal (M i) U (V i) (X i))` of independent
matrix-normal observations `X i ~ MN(M i, U, V i)`. -/
def matrixNormalMultiLogLik (X M : ∀ i, Matrix ι (κ i) ℝ)
    (V : ∀ i, Matrix (κ i) (κ i) ℝ) (U : Matrix ι ι ℝ) : ℝ :=
  ∑ i, Real.log (matrixNormalPDFReal (M i) U (V i) (X i))

/-- Unfolding lemma for `matrixNormalMultiLogLik`. -/
@[simp, grind =]
theorem matrixNormalMultiLogLik_def (X M : ∀ i, Matrix ι (κ i) ℝ)
    (V : ∀ i, Matrix (κ i) (κ i) ℝ) (U : Matrix ι ι ℝ) :
    matrixNormalMultiLogLik X M V U =
      ∑ i, Real.log (matrixNormalPDFReal (M i) U (V i) (X i)) := rfl

private lemma trace_mul_mul_transpose_comm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (Y : Matrix m n ℝ) (B : Matrix n n ℝ) :
    (A * Y * B * Yᵀ).trace = (B * Yᵀ * A * Y).trace := by
  calc
    (A * Y * B * Yᵀ).trace = ((A * Y) * (B * Yᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((B * Yᵀ) * (A * Y)).trace := Matrix.trace_mul_comm _ _
    _ = (B * Yᵀ * A * Y).trace := by simp only [Matrix.mul_assoc]

/-- **Exact affine reduction of the multi-sample matrix-normal log-likelihood**: for
positive-definite `U` and `V i`, `matrixNormalMultiLogLik X M V U` equals
`-(1 / 2) * (matrixNormalNegLogObj (matrixNormalSampleSize κ) (matrixNormalScatter X M V) U + C)`,
where `C` depends only on `ι`, `κ`, and `V`. -/
theorem matrixNormalMultiLogLik_eq_of_posDef (X M : ∀ i, Matrix ι (κ i) ℝ)
    (V : ∀ i, Matrix (κ i) (κ i) ℝ) {U : Matrix ι ι ℝ}
    (hU : U.PosDef) (hV : ∀ i, (V i).PosDef) :
    matrixNormalMultiLogLik X M V U =
      -(1 / 2 : ℝ) * (matrixNormalNegLogObj (matrixNormalSampleSize κ : ℝ)
        (matrixNormalScatter X M V) U +
        ((Fintype.card ι : ℝ) * (matrixNormalSampleSize κ : ℝ) * Real.log (2 * Real.pi) +
          (Fintype.card ι : ℝ) * ∑ i, Real.log (V i).det)) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hU_det : 0 < U.det := hU.det_pos
  have hterm (i : I) :
      Real.log (matrixNormalPDFReal (M i) U (V i) (X i)) =
        -(1 / 2 : ℝ) * ((Fintype.card (κ i) : ℝ) * Real.log U.det +
          (U⁻¹ * ((X i - M i) * (V i)⁻¹ * (X i - M i)ᵀ)).trace +
          ((Fintype.card ι : ℝ) * (Fintype.card (κ i) : ℝ) * Real.log (2 * Real.pi) +
            (Fintype.card ι : ℝ) * Real.log (V i).det)) := by
    have hVi_det : 0 < (V i).det := (hV i).det_pos
    rw [matrixNormalPDFReal_of_posDef (M i) (X i) hU (hV i)]
    have hp1 : 0 < (2 * Real.pi) ^ (-((Fintype.card ι : ℝ) * Fintype.card (κ i)) / 2) :=
      Real.rpow_pos_of_pos hpi _
    have hp2 : 0 < U.det ^ (-(Fintype.card (κ i) : ℝ) / 2) := Real.rpow_pos_of_pos hU_det _
    have hp3 : 0 < (V i).det ^ (-(Fintype.card ι : ℝ) / 2) := Real.rpow_pos_of_pos hVi_det _
    have hp4 : 0 < Real.exp (-((V i)⁻¹ * (X i - M i)ᵀ * U⁻¹ * (X i - M i)).trace / 2) :=
      Real.exp_pos _
    rw [Real.log_mul (mul_pos (mul_pos hp1 hp2) hp3).ne' hp4.ne',
      Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne',
      Real.log_mul hp1.ne' hp2.ne',
      Real.log_rpow hpi, Real.log_rpow hU_det, Real.log_rpow hVi_det, Real.log_exp]
    have htr : ((V i)⁻¹ * (X i - M i)ᵀ * U⁻¹ * (X i - M i)).trace =
        (U⁻¹ * ((X i - M i) * (V i)⁻¹ * (X i - M i)ᵀ)).trace := by
      rw [← trace_mul_mul_transpose_comm U⁻¹ (X i - M i) (V i)⁻¹]
      simp only [Matrix.mul_assoc]
    rw [htr]
    ring
  have htr_sum :
      ∑ i, (U⁻¹ * ((X i - M i) * (V i)⁻¹ * (X i - M i)ᵀ)).trace =
        (U⁻¹ * matrixNormalScatter X M V).trace := by
    rw [matrixNormalScatter_def, Matrix.mul_sum, Matrix.trace_sum]
  have hcard_sum : (∑ i : I, (Fintype.card (κ i) : ℝ)) = (matrixNormalSampleSize κ : ℝ) := by
    simp [matrixNormalSampleSize_def]
  simp only [matrixNormalMultiLogLik_def, hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, htr_sum, hcard_sum, matrixNormalNegLogObj_def]

/-- **Global maximum likelihood optimality of `matrixNormalCovMLE`**: when the pooled scatter
matrix is positive definite, `0 < matrixNormalSampleSize κ`, and every `V i` is positive definite,
`matrixNormalCovMLE X M V` globally maximizes `matrixNormalMultiLogLik X M V` over
`{U : Matrix ι ι ℝ | U.PosDef}`. -/
theorem isGlobalMaxOn_matrixNormalMultiLogLik {X M : ∀ i, Matrix ι (κ i) ℝ}
    {V : ∀ i, Matrix (κ i) (κ i) ℝ} (hS : (matrixNormalScatter X M V).PosDef)
    (hN : 0 < matrixNormalSampleSize κ) (hV : ∀ i, (V i).PosDef) :
    IsMaxOn (matrixNormalMultiLogLik X M V) {U : Matrix ι ι ℝ | U.PosDef}
      (matrixNormalCovMLE X M V) := by
  rw [isMaxOn_iff]
  intro U hU
  have hN_pos : (0 : ℝ) < (matrixNormalSampleSize κ : ℝ) := Nat.cast_pos.mpr hN
  have hmle_pd : (matrixNormalCovMLE X M V).PosDef := posDef_matrixNormalCovMLE hS hN
  rw [matrixNormalMultiLogLik_eq_of_posDef X M V hU hV,
    matrixNormalMultiLogLik_eq_of_posDef X M V hmle_pd hV]
  have hobj := matrixNormalNegLogObj_le hN_pos hU hS
  rw [← matrixNormalCovMLE_def] at hobj
  linarith

/-- **Uniqueness of the matrix-normal covariance MLE**: under the hypotheses of
`isGlobalMaxOn_matrixNormalMultiLogLik`, any positive-definite maximizer of
`matrixNormalMultiLogLik X M V` over `{U : Matrix ι ι ℝ | U.PosDef}` equals
`matrixNormalCovMLE X M V`. -/
theorem eq_matrixNormalCovMLE_of_isMaxOn {X M : ∀ i, Matrix ι (κ i) ℝ}
    {V : ∀ i, Matrix (κ i) (κ i) ℝ} (hS : (matrixNormalScatter X M V).PosDef)
    (hN : 0 < matrixNormalSampleSize κ) (hV : ∀ i, (V i).PosDef)
    {U : Matrix ι ι ℝ} (hU : U.PosDef)
    (hmax : IsMaxOn (matrixNormalMultiLogLik X M V) {W : Matrix ι ι ℝ | W.PosDef} U) :
    U = matrixNormalCovMLE X M V := by
  have hmle_pd : (matrixNormalCovMLE X M V).PosDef := posDef_matrixNormalCovMLE hS hN
  have hle₁ : matrixNormalMultiLogLik X M V U ≤
      matrixNormalMultiLogLik X M V (matrixNormalCovMLE X M V) :=
    isGlobalMaxOn_matrixNormalMultiLogLik hS hN hV hU
  have hle₂ : matrixNormalMultiLogLik X M V (matrixNormalCovMLE X M V) ≤
      matrixNormalMultiLogLik X M V U := hmax hmle_pd
  have heq : matrixNormalMultiLogLik X M V U =
      matrixNormalMultiLogLik X M V (matrixNormalCovMLE X M V) := le_antisymm hle₁ hle₂
  rw [matrixNormalMultiLogLik_eq_of_posDef X M V hU hV,
    matrixNormalMultiLogLik_eq_of_posDef X M V hmle_pd hV] at heq
  have hobj_eq : matrixNormalNegLogObj (matrixNormalSampleSize κ : ℝ)
      (matrixNormalScatter X M V) U =
      matrixNormalNegLogObj (matrixNormalSampleSize κ : ℝ)
        (matrixNormalScatter X M V) (((matrixNormalSampleSize κ : ℝ))⁻¹ •
          matrixNormalScatter X M V) := by
    rw [← matrixNormalCovMLE_def]
    linarith
  exact (matrixNormalNegLogObj_eq_iff (Nat.cast_pos.mpr hN) hU hS).mp hobj_eq

/-- Strict suboptimality of every positive-definite matrix `U ≠ matrixNormalCovMLE X M V`. -/
theorem matrixNormalMultiLogLik_lt_of_ne {X M : ∀ i, Matrix ι (κ i) ℝ}
    {V : ∀ i, Matrix (κ i) (κ i) ℝ} (hS : (matrixNormalScatter X M V).PosDef)
    (hN : 0 < matrixNormalSampleSize κ) (hV : ∀ i, (V i).PosDef)
    {U : Matrix ι ι ℝ} (hU : U.PosDef) (hne : U ≠ matrixNormalCovMLE X M V) :
    matrixNormalMultiLogLik X M V U <
      matrixNormalMultiLogLik X M V (matrixNormalCovMLE X M V) := by
  refine lt_of_le_of_ne (isGlobalMaxOn_matrixNormalMultiLogLik hS hN hV hU) fun heq ↦ hne ?_
  exact eq_matrixNormalCovMLE_of_isMaxOn hS hN hV hU fun W hW ↦
    (isGlobalMaxOn_matrixNormalMultiLogLik hS hN hV hW).trans_eq heq.symm

end LogLikAndOptimality

end MultiSampleMLE

/-! ### 4. Kronecker Mahalanobis Chi-Squared Calibration -/

section KroneckerCalibration

/-- **Kronecker Mahalanobis pushforward law**: for positive-definite `U : Matrix ι ι ℝ` and
`V : Matrix κ κ ℝ`, pushing `matrixNormalMeasure M U V` forward along
`X ↦ (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace` yields
`chiSquaredMeasure (Fintype.card ι * Fintype.card κ)`. -/
theorem map_trace_inv_mul_matrixNormalMeasure {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ} (hU : U.PosDef) (hV : V.PosDef) :
    (matrixNormalMeasure M U V).map (fun X ↦ (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace) =
      chiSquaredMeasure (Fintype.card ι * Fintype.card κ) := by
  have hcenter : (matrixNormalMeasure M U V).map (fun X ↦ X - M) =
      matrixNormalMeasure 0 U V := by
    have haff := map_mul_mul_add_matrixNormalMeasure M hU.posSemidef hV.posSemidef
      (1 : Matrix ι ι ℝ) (1 : Matrix κ κ ℝ) (-M)
    simpa only [Matrix.one_mul, Matrix.mul_one, ← sub_eq_add_neg, sub_self, Matrix.transpose_one]
      using haff
  have hvec : (matrixNormalMeasure M U V).map (fun X ↦ WithLp.toLp 2 (X - M).vec) =
      multivariateGaussian 0 (V ⊗ₖ U) := by
    have h0 : WithLp.toLp 2 (0 : Matrix ι κ ℝ).vec = 0 := by ext; simp
    calc
      (matrixNormalMeasure M U V).map (fun X ↦ WithLp.toLp 2 (X - M).vec)
          = ((matrixNormalMeasure M U V).map (fun X ↦ X - M)).map
              (fun Y : Matrix ι κ ℝ ↦ WithLp.toLp 2 Y.vec) := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            rfl
      _ = (matrixNormalMeasure 0 U V).map (fun Y : Matrix ι κ ℝ ↦ WithLp.toLp 2 Y.vec) := by
            rw [hcenter]
      _ = multivariateGaussian 0 (V ⊗ₖ U) := by
            rw [map_vec_matrixNormalMeasure 0 hU.posSemidef hV.posSemidef, h0]
  have hquad (X : Matrix ι κ ℝ) :
      mahalanobisForm (V ⊗ₖ U) (WithLp.toLp 2 (X - M).vec) =
        (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace := by
    rw [mahalanobisForm_def, Matrix.inv_kronecker, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial]
    rw [dotProduct_comm,
      hV.isHermitian.isSymm.inv.vec_dotProduct_kronecker_mulVec_vec (X - M) U⁻¹ (X - M)]
    calc
      ((X - M)ᵀ * U⁻¹ * (X - M) * V⁻¹).trace
          = ((X - M)ᵀ * (U⁻¹ * (X - M) * V⁻¹)).trace := by simp only [Matrix.mul_assoc]
      _ = ((U⁻¹ * (X - M) * V⁻¹) * (X - M)ᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace := by simp only [Matrix.mul_assoc]
  have hcomp : (fun X : Matrix ι κ ℝ ↦ (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace) =
      mahalanobisForm (V ⊗ₖ U) ∘ (fun X : Matrix ι κ ℝ ↦ WithLp.toLp 2 (X - M).vec) :=
    funext fun X ↦ (hquad X).symm
  have hmeas_mah : Measurable (mahalanobisForm (V ⊗ₖ U)) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt (hV.kronecker hU))]
    fun_prop
  calc
    (matrixNormalMeasure M U V).map (fun X ↦ (U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace)
        = ((matrixNormalMeasure M U V).map (fun X ↦ WithLp.toLp 2 (X - M).vec)).map
            (mahalanobisForm (V ⊗ₖ U)) := by
          rw [hcomp, Measure.map_map hmeas_mah (by fun_prop)]
    _ = (multivariateGaussian 0 (V ⊗ₖ U)).map (mahalanobisForm (V ⊗ₖ U)) := by
          rw [hvec]
    _ = chiSquaredMeasure (Fintype.card (κ × ι)) :=
          map_mahalanobisForm_multivariateGaussian_zero (hV.kronecker hU)
    _ = chiSquaredMeasure (Fintype.card ι * Fintype.card κ) := by
          rw [Fintype.card_prod, Nat.cast_mul, mul_comm]

/-- **Kronecker Mahalanobis chi-squared calibration (`HasLaw` form)**: if a random matrix
`X : Ω → Matrix ι κ ℝ` has law `matrixNormalMeasure M U V` with positive-definite `U` and `V`,
then `(U⁻¹ * (X - M) * V⁻¹ * (X - M)ᵀ).trace` has law
`chiSquaredMeasure (Fintype.card ι * Fintype.card κ)`. -/
theorem hasLaw_trace_inv_mul_matrixNormal {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Matrix ι κ ℝ} {M : Matrix ι κ ℝ} {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosDef) (hV : V.PosDef) (hX : HasLaw X (matrixNormalMeasure M U V) P) :
    HasLaw (fun ω ↦ (U⁻¹ * (X ω - M) * V⁻¹ * (X ω - M)ᵀ).trace)
      (chiSquaredMeasure (Fintype.card ι * Fintype.card κ)) P := by
  have hmeas : Measurable (fun Y : Matrix ι κ ℝ ↦ (U⁻¹ * (Y - M) * V⁻¹ * (Y - M)ᵀ).trace) := by
    fun_prop
  exact (HasLaw.mk hmeas.aemeasurable (map_trace_inv_mul_matrixNormalMeasure M hU hV)).fun_comp hX

end KroneckerCalibration

/-! ### 5. Concrete Two-Dimensional Positive and Negative Witnesses -/

section NonVacuityWitnesses

/-- **Concrete `Fin 2` positive witness**: two orthogonal rank-1 column observations
`![1, 0]` and `![0, 1]` in `ℝ²` (`I = Fin 2`, `ι = Fin 2`, `κ _ = Fin 1`) span `ℝ²`, yield
positive-definite scatter `matrixNormalScatter X M V = 1` and positive-definite covariance MLE
`matrixNormalCovMLE X M V = (2 : ℝ)⁻¹ • 1`, and uniquely maximize `matrixNormalMultiLogLik`
over `{U : Matrix (Fin 2) (Fin 2) ℝ | U.PosDef}`. -/
theorem exists_fin2_matrixNormalCovMLE_witness :
    Nontrivial (Fin 2) ∧
      ∃ (X M : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ) (V : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
        (∀ i, (V i).PosDef) ∧
        0 < matrixNormalSampleSize (fun _ : Fin 2 ↦ Fin 1) ∧
        (matrixNormalScatter X M V).PosDef ∧
        (matrixNormalCovMLE X M V).PosDef ∧
        IsMaxOn (matrixNormalMultiLogLik X M V) {U : Matrix (Fin 2) (Fin 2) ℝ | U.PosDef}
          (matrixNormalCovMLE X M V) ∧
        (∀ U : Matrix (Fin 2) (Fin 2) ℝ, U.PosDef →
          IsMaxOn (matrixNormalMultiLogLik X M V) {W : Matrix (Fin 2) (Fin 2) ℝ | W.PosDef} U →
          U = matrixNormalCovMLE X M V) := by
  let X : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun i ↦
    Matrix.replicateCol (Fin 1) (if i = 0 then ![1, 0] else ![0, 1])
  let M : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ 0
  let V : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hV : ∀ i, (V i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hN : 0 < matrixNormalSampleSize (fun _ : Fin 2 ↦ Fin 1) := by
    simp [matrixNormalSampleSize_def]
  have hS : (matrixNormalScatter X M V).PosDef := by
    rw [posDef_matrixNormalScatter_iff X M V hV]
    intro v hv
    ext r
    fin_cases r
    · simpa [X, M, Fin.sum_univ_two] using hv 0 0
    · simpa [X, M, Fin.sum_univ_two] using hv 1 0
  exact ⟨inferInstance, X, M, V, hV, hN, hS, posDef_matrixNormalCovMLE hS hN,
    isGlobalMaxOn_matrixNormalMultiLogLik hS hN hV,
    fun U hU hmax ↦ eq_matrixNormalCovMLE_of_isMaxOn hS hN hV hU hmax⟩

/-- **Concrete `Fin 2` negative witness**: a single rank-1 observation `![1, 0]` in `ℝ²`
(`I = Fin 1`, `ι = Fin 2`, `κ _ = Fin 1`) produces a positive semidefinite but singular scatter
matrix (`S.det = 0`, `¬ S.PosDef`, `¬ (matrixNormalCovMLE X M V).PosDef`) and an unbounded
`matrixNormalMultiLogLik` over `{U : Matrix (Fin 2) (Fin 2) ℝ | U.PosDef}`. -/
theorem exists_fin2_singular_scatter_unbounded_logLik_witness :
    Nontrivial (Fin 2) ∧
      ∃ (X M : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ) (V : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ),
        (∀ i, (V i).PosDef) ∧
        (matrixNormalScatter X M V).PosSemidef ∧
        (matrixNormalScatter X M V).det = 0 ∧
        ¬ (matrixNormalScatter X M V).PosDef ∧
        ¬ (matrixNormalCovMLE X M V).PosDef ∧
        ∀ B : ℝ, ∃ U : Matrix (Fin 2) (Fin 2) ℝ,
          U.PosDef ∧ B < matrixNormalMultiLogLik X M V U := by
  let X : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.replicateCol (Fin 1) ![1, 0]
  let M : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ 0
  let V : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hV : ∀ i, (V i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hS_psd : (matrixNormalScatter X M V).PosSemidef :=
    posSemidef_matrixNormalScatter X M V fun i ↦ (hV i).posSemidef
  have hS_not_pd : ¬ (matrixNormalScatter X M V).PosDef := by
    rw [posDef_matrixNormalScatter_iff X M V hV]
    intro hspan
    have hcontra := hspan ![0, 1] fun i j ↦ by
      fin_cases i
      fin_cases j
      simp [X, M, Fin.sum_univ_two]
    have h1 := congrFun hcontra 1
    norm_num at h1
  have hS_det : (matrixNormalScatter X M V).det = 0 := by
    by_contra hne
    exact hS_not_pd (hS_psd.posDef_iff_det_ne_zero.mpr hne)
  have hmle_not_pd : ¬ (matrixNormalCovMLE X M V).PosDef := by
    intro hpd
    have hmle_eq : matrixNormalCovMLE X M V = matrixNormalScatter X M V := by
      simp [matrixNormalCovMLE_def, matrixNormalSampleSize_def]
    rw [hmle_eq] at hpd
    exact hS_not_pd hpd
  refine ⟨inferInstance, X, M, V, hV, hS_psd, hS_det, hS_not_pd, hmle_not_pd, fun B ↦ ?_⟩
  have hN : (0 : ℝ) < (matrixNormalSampleSize (fun _ : Fin 1 ↦ Fin 1) : ℝ) := by
    simp [matrixNormalSampleSize_def]
  let C : ℝ := (Fintype.card (Fin 2) : ℝ) *
      (matrixNormalSampleSize (fun _ : Fin 1 ↦ Fin 1) : ℝ) * Real.log (2 * Real.pi) +
    (Fintype.card (Fin 2) : ℝ) * ∑ i : Fin 1, Real.log (V i).det
  obtain ⟨U, hU_pd, hU_gt⟩ := not_bddAbove_neg_matrixNormalNegLogObj_of_not_posDef
    hN hS_psd hS_not_pd (2 * B + C)
  refine ⟨U, hU_pd, ?_⟩
  rw [matrixNormalMultiLogLik_eq_of_posDef X M V hU_pd hV]
  change B < -(1 / 2 : ℝ) * (matrixNormalNegLogObj
    (matrixNormalSampleSize (fun _ : Fin 1 ↦ Fin 1) : ℝ) (matrixNormalScatter X M V) U + C)
  linarith

end NonVacuityWitnesses

end ProbabilityTheory

end
