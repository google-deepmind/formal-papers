module

public import PaperLib.Statistics.Robust.ScatterLoss
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Complex Scatter Matrix M-Estimators and Hermitian Matrix Calculus

M-estimation for complex Hermitian scatter and covariance matrices on canonical `Mathlib` and
`TauCeti` carriers (`Matrix.sampleCovariance`), proved under standard Lean axioms:
1. Weighted sample covariance matrices (`weightedSampleCovMatrix`, reducing to
   `Matrix.sampleCovariance` at unit weights), M-estimator objectives (`scatterMObjective`),
   Gaussian global optimality at `Matrix.sampleCovariance`, and Tyler scale invariance,
   consistency-factor scaling (`tylerConsistencyFactor`), and unit mean normalized weights.
2. Complex Hermitian matrix calculus along $t \mapsto S_0 + t H$ and rank-one updates
   $a a^{\mathsf{H}}$, giving Jaffer's stationarity condition (`jaffer_condition_of_isLocalMin`).

## Main declarations

* `ProbabilityTheory.weightedSampleCovMatrix`, `ProbabilityTheory.scatterMObjective`,
  `ProbabilityTheory.tylerConsistencyFactor`.
* `Matrix.PosDef.det_re_pos`, `Matrix.PosDef.neg_log_det_inv_re`,
  `ProbabilityTheory.scatterMObjective_gaussScatterLoss`,
  `ProbabilityTheory.scatterMObjective_gaussScatterLoss_le`,
  `ProbabilityTheory.scatterMObjective_gaussScatterLoss_eq_iff`,
  `ProbabilityTheory.scatterMObjective_tylerScatterLoss_smul`,
  `ProbabilityTheory.tylerConsistencyFactor_smul`, `ProbabilityTheory.tylerNormalizedWeight_smul`,
  `ProbabilityTheory.weightedSampleCovMatrix_tylerNormalized_smul`,
  `ProbabilityTheory.mean_tylerNormalizedWeight_eq_one`.
* `Matrix.hasDerivAt_inv_add_smul`, `Matrix.hasDerivAt_log_det_re_add_smul`,
  `Matrix.hasDerivAt_neg_log_det_inv_re_add_smul`, `Matrix.hasDerivAt_quadForm_inv_add_smul`,
  `Matrix.re_dotProduct_inv_mul_vecMulVec_mul_inv`,
  `ProbabilityTheory.hasDerivAt_scatterMObjective_add_smul_vecMulVec`,
  `ProbabilityTheory.jaffer_condition_of_isLocalMin`.

## References

* Christoph F. Mecklenbräuker, Peter Gerstoft, Esa Ollila, Yongsung Park, *Robust and Sparse
  M-Estimation of DOA*, arXiv:2301.06213 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped ComplexOrder Matrix MatrixOrder

/-! ### 1. Weighted Sample Covariance, M-Estimator Objective, and Invariance -/

namespace ProbabilityTheory

/-- Weighted sample covariance matrix `L⁻¹ (Y * diag(w) * Yᴴ)` with real weights `w : κ → ℝ`. -/
def weightedSampleCovMatrix {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Y : Matrix ι κ ℂ) (w : κ → ℝ) : Matrix ι ι ℂ :=
  ((Fintype.card κ : ℂ)⁻¹) • (Y * Matrix.diagonal (fun ℓ ↦ (w ℓ : ℂ)) * Yᴴ)

/-- Definitional equation for `ProbabilityTheory.weightedSampleCovMatrix`. -/
theorem weightedSampleCovMatrix_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Y : Matrix ι κ ℂ) (w : κ → ℝ) : weightedSampleCovMatrix Y w =
      ((Fintype.card κ : ℂ)⁻¹) • (Y * Matrix.diagonal (fun ℓ ↦ (w ℓ : ℂ)) * Yᴴ) := by rfl

/-- Entrywise formula for `ProbabilityTheory.weightedSampleCovMatrix`. -/
@[simp, grind =]
theorem weightedSampleCovMatrix_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Y : Matrix ι κ ℂ) (w : κ → ℝ) (i j : ι) : weightedSampleCovMatrix Y w i j =
      ((Fintype.card κ : ℂ)⁻¹) * ∑ ℓ : κ, Y i ℓ * (w ℓ : ℂ) * star (Y j ℓ) := by
  conv_lhs => rw [weightedSampleCovMatrix_def, Matrix.smul_apply, Matrix.mul_apply]
  simp [Matrix.mul_diagonal, mul_assoc]

/-- Rank-one outer-product decomposition of `weightedSampleCovMatrix Y w` over columns. -/
theorem weightedSampleCovMatrix_eq_inv_smul_sum_vecMulVec {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] (Y : Matrix ι κ ℂ) (w : κ → ℝ) :
    weightedSampleCovMatrix Y w = ((Fintype.card κ : ℂ)⁻¹) •
      ∑ ℓ : κ, (w ℓ : ℂ) • Matrix.vecMulVec (fun i ↦ Y i ℓ) (star (fun i ↦ Y i ℓ)) := by
  ext i j
  simp only [weightedSampleCovMatrix_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- With constant unit weights `fun _ ↦ 1`, `weightedSampleCovMatrix` equals
`Y.sampleCovariance`. -/
@[simp]
theorem weightedSampleCovMatrix_const_one {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Y : Matrix ι κ ℂ) : weightedSampleCovMatrix Y (fun _ ↦ 1) = Y.sampleCovariance := by
  ext i j; simp [Matrix.sampleCovariance_apply, one_div, Complex.real_smul]

/-- With unit weights `1 : κ → ℝ`, `weightedSampleCovMatrix Y 1 = Y.sampleCovariance`. -/
theorem weightedSampleCovMatrix_one {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Y : Matrix ι κ ℂ) : weightedSampleCovMatrix Y 1 = Y.sampleCovariance :=
  weightedSampleCovMatrix_const_one Y

/-- For any real weight vector `w : κ → ℝ`, `weightedSampleCovMatrix Y w` is Hermitian. -/
theorem isHermitian_weightedSampleCovMatrix {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Y : Matrix ι κ ℂ) (w : κ → ℝ) : (weightedSampleCovMatrix Y w).IsHermitian := by
  have hD : (Matrix.diagonal (fun ℓ : κ ↦ (w ℓ : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)
  have hprod : (Y * Matrix.diagonal (fun ℓ ↦ (w ℓ : ℂ)) * Yᴴ).IsHermitian := by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
      Matrix.isHermitian_conjTranspose_mul_mul Yᴴ hD
  rw [weightedSampleCovMatrix_def]; exact IsSelfAdjoint.smul (by simp) hprod

/-- When all weights are nonnegative, `weightedSampleCovMatrix Y w` is positive semidefinite. -/
theorem posSemidef_weightedSampleCovMatrix {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] (Y : Matrix ι κ ℂ) {w : κ → ℝ} (hw : ∀ ℓ, 0 ≤ w ℓ) :
    (weightedSampleCovMatrix Y w).PosSemidef := by
  have := Fintype.ofFinite ι
  have hD : (Matrix.diagonal (fun ℓ : κ ↦ (w ℓ : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun ℓ ↦ RCLike.ofReal_nonneg.mpr (hw ℓ)
  have hcast : ((Fintype.card κ : ℂ)⁻¹) • (Y * Matrix.diagonal (fun ℓ ↦ (w ℓ : ℂ)) * Yᴴ) =
      (Fintype.card κ : ℝ)⁻¹ • (Y * Matrix.diagonal (fun ℓ ↦ (w ℓ : ℂ)) * Yᴴ) := by
    ext i j; simp [Complex.real_smul]
  rw [weightedSampleCovMatrix_def, hcast]
  exact (hD.mul_mul_conjTranspose_same Y).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The scatter M-estimator objective
`((card κ) * b)⁻¹ * ∑ ℓ, ρ (Re (y_ℓᴴ S⁻¹ y_ℓ)) - Real.log (Re (det S⁻¹))`. -/
def scatterMObjective {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (ρ : ℝ → ℝ) (b : ℝ) (Y : Matrix ι κ ℂ) (S : Matrix ι ι ℂ) : ℝ :=
  ((Fintype.card κ : ℝ) * b)⁻¹ *
      (∑ ℓ : κ, ρ ((star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re)) - Real.log S⁻¹.det.re

/-- Definitional equation for `ProbabilityTheory.scatterMObjective`. -/
theorem scatterMObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (ρ : ℝ → ℝ) (b : ℝ) (Y : Matrix ι κ ℂ) (S : Matrix ι ι ℂ) :
    scatterMObjective ρ b Y S = ((Fintype.card κ : ℝ) * b)⁻¹ *
      (∑ ℓ : κ, ρ ((star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re)) -
        Real.log S⁻¹.det.re := by rfl

/-- The normalized Tyler consistency factor
`b_Tyler(Y, S) = (card κ)⁻¹ * ∑ ℓ, u_Tyler(Re (y_ℓᴴ S⁻¹ y_ℓ))`. -/
def tylerConsistencyFactor {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Y : Matrix ι κ ℂ) (S : Matrix ι ι ℂ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ *
    ∑ ℓ : κ, tylerScatterWeight (Fintype.card ι)
      ((star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re)

/-- Definitional equation for `ProbabilityTheory.tylerConsistencyFactor`. -/
theorem tylerConsistencyFactor_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Y : Matrix ι κ ℂ) (S : Matrix ι ι ℂ) :
    tylerConsistencyFactor Y S = (Fintype.card κ : ℝ)⁻¹ *
      ∑ ℓ : κ, tylerScatterWeight (Fintype.card ι)
        ((star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) := by rfl

end ProbabilityTheory

namespace Matrix

section ComplexPosDefDeterminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma ofReal_det_re_of_isHermitian {S : Matrix ι ι ℂ} (hS : S.IsHermitian) :
    (S.det.re : ℂ) = S.det :=
  Complex.ext rfl (by rw [hS.det_eq_prod_eigenvalues]; simp [← Complex.ofReal_prod])

/-- The determinant of a complex positive-definite matrix has strictly positive real part. -/
theorem PosDef.det_re_pos {S : Matrix ι ι ℂ} (hS : S.PosDef) : 0 < S.det.re := by
  rw [hS.isHermitian.det_eq_prod_eigenvalues]
  simpa [← Complex.ofReal_prod] using Finset.prod_pos fun i _ ↦ hS.eigenvalues_pos i

/-- For a complex positive-definite matrix `S`, `-Real.log S⁻¹.det.re = Real.log S.det.re`. -/
theorem PosDef.neg_log_det_inv_re {S : Matrix ι ι ℂ} (hS : S.PosDef) :
    -Real.log S⁻¹.det.re = Real.log S.det.re := by
  have hSdet : S.det = (S.det.re : ℂ) := (ofReal_det_re_of_isHermitian hS.isHermitian).symm
  have hdet_inv : S⁻¹.det = (((S.det.re)⁻¹ : ℝ) : ℂ) := by
    calc S⁻¹.det = (S.det)⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      _ = ((S.det.re : ℂ))⁻¹ := by rw [← hSdet]
      _ = (((S.det.re)⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv]
  rw [hdet_inv, Complex.ofReal_re, Real.log_inv, neg_neg]

end ComplexPosDefDeterminant

end Matrix

namespace ProbabilityTheory

section GaussAndTyler

private lemma sampleCovariance_eq_inv_smul_sum_vecMulVec {ι κ : Type*} [Fintype κ]
    (Y : Matrix ι κ ℂ) :
    Y.sampleCovariance = ((Fintype.card κ : ℂ)⁻¹) •
      ∑ ℓ : κ, Matrix.vecMulVec (fun i ↦ Y i ℓ) (star (fun i ↦ Y i ℓ)) := by
  ext i j
  simp [Matrix.sampleCovariance_apply, one_div, Complex.real_smul, Matrix.sum_apply,
    Matrix.vecMulVec_apply]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- For positive-definite `S`, `scatterMObjective` rewrites `-Real.log S⁻¹.det.re` as
`+Real.log S.det.re`. -/
theorem scatterMObjective_eq_add_log_det {ρ : ℝ → ℝ} {b : ℝ} {Y : Matrix ι κ ℂ}
    {S : Matrix ι ι ℂ} (hS : S.PosDef) :
    scatterMObjective ρ b Y S = ((Fintype.card κ : ℝ) * b)⁻¹ *
      (∑ ℓ : κ, ρ ((star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re)) + Real.log S.det.re := by
  rw [scatterMObjective_def, sub_eq_add_neg, hS.neg_log_det_inv_re]

/-- Specialization of `scatterMObjective` to Gaussian loss `ρ_Gauss(t) = t` and `b = 1`. -/
theorem scatterMObjective_gaussScatterLoss {Y : Matrix ι κ ℂ} {S : Matrix ι ι ℂ} (hS : S.PosDef) :
    scatterMObjective gaussScatterLoss 1 Y S =
      (S⁻¹ * Y.sampleCovariance).trace.re + Real.log S.det.re := by
  rw [scatterMObjective_eq_add_log_det hS]; congr 1
  have htr : (S⁻¹ * Y.sampleCovariance).trace =
      ((Fintype.card κ : ℂ)⁻¹) * ∑ ℓ : κ, star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ) := by
    rw [sampleCovariance_eq_inv_smul_sum_vecMulVec, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
    exact congrArg _ (Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm])
  have hre : (S⁻¹ * Y.sampleCovariance).trace.re =
      (Fintype.card κ : ℝ)⁻¹ * ∑ ℓ : κ, (star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re := by
    rw [htr, show ((Fintype.card κ : ℂ)⁻¹) = (((Fintype.card κ : ℝ)⁻¹ : ℝ) : ℂ) by simp,
      Complex.re_ofReal_mul, Complex.re_sum]
  rw [hre, mul_one]; simp only [gaussScatterLoss_apply]

private lemma eq_one_of_eigenvalues_eq_one_complex {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (heig : ∀ i, hM.eigenvalues i = 1) : M = 1 := by
  conv_lhs => rw [hM.spectral_theorem]
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) = (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [heig i]
    · simp [hij]
  rw [Unitary.conjStarAlgAut_apply, hdiag, mul_one]
  exact Unitary.coe_mul_star_self hM.eigenvectorUnitary

private lemma det_re_and_trace_re_eq_eigenvalues {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    M.det.re = ∏ i : ι, hM.eigenvalues i ∧ M.trace.re = ∑ i : ι, hM.eigenvalues i :=
  ⟨by rw [hM.det_eq_prod_eigenvalues]; simp [← Complex.ofReal_prod],
    by rw [hM.trace_eq_sum_eigenvalues, Complex.re_sum]; simp⟩

private lemma log_det_re_le_trace_re_sub_card {M : Matrix ι ι ℂ} (hM : M.PosDef) :
    Real.log M.det.re ≤ M.trace.re - Fintype.card ι := by
  obtain ⟨hdet, htr⟩ := det_re_and_trace_re_eq_eigenvalues hM.isHermitian
  rw [hdet, Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne', htr]
  calc ∑ i : ι, Real.log (hM.isHermitian.eigenvalues i)
      ≤ ∑ i : ι, (hM.isHermitian.eigenvalues i - 1) :=
        Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i)
    _ = (∑ i : ι, hM.isHermitian.eigenvalues i) - Fintype.card ι := by
          simp [Finset.sum_sub_distrib]

private lemma log_det_re_lt_trace_re_sub_card {M : Matrix ι ι ℂ} (hM : M.PosDef)
    (hne : M ≠ 1) : Real.log M.det.re < M.trace.re - Fintype.card ι := by
  obtain ⟨hdet, htr⟩ := det_re_and_trace_re_eq_eigenvalues hM.isHermitian
  have ⟨i₀, hi₀⟩ : ∃ i : ι, hM.isHermitian.eigenvalues i ≠ 1 := by
    by_contra hall; push Not at hall
    exact hne (eq_one_of_eigenvalues_eq_one_complex hM.isHermitian hall)
  rw [hdet, Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne', htr]
  calc ∑ i : ι, Real.log (hM.isHermitian.eigenvalues i)
      < ∑ i : ι, (hM.isHermitian.eigenvalues i - 1) :=
        Finset.sum_lt_sum (fun i _ ↦ Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i))
          ⟨i₀, Finset.mem_univ i₀, Real.log_lt_sub_one_of_pos (hM.eigenvalues_pos i₀) hi₀⟩
    _ = (∑ i : ι, hM.isHermitian.eigenvalues i) - Fintype.card ι := by
          simp [Finset.sum_sub_distrib]

private lemma gauss_sandwich_reduction {S₀ S₁ : Matrix ι ι ℂ} (hS₀ : S₀.PosDef)
    (hS₁ : S₁.PosDef) :
    let M : Matrix ι ι ℂ := CFC.sqrt S₀ * S₁⁻¹ * CFC.sqrt S₀
    M.PosDef ∧ M.trace.re = (S₁⁻¹ * S₀).trace.re ∧
      Real.log M.det.re = Real.log S₀.det.re - Real.log S₁.det.re ∧ (M = 1 ↔ S₁ = S₀) := by
  let R : Matrix ι ι ℂ := CFC.sqrt S₀
  let M : Matrix ι ι ℂ := R * S₁⁻¹ * R
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₀)).isHermitian
  have hR_unit : IsUnit R := hS₀.isStrictlyPositive.isUnit_cfcSqrt S₀
  have hR_sq : R * R = S₀ := CFC.sqrt_mul_sqrt_self S₀ hS₀.posSemidef.nonneg
  have hM_pd : M.PosDef := by
    have hconj : Rᴴ * S₁⁻¹ * R = M := by rw [hR_herm.eq]
    rw [← hconj]
    exact hS₁.inv.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hR_unit)
  have hM_tr : M.trace.re = (S₁⁻¹ * S₀).trace.re := by
    rw [show M.trace = (S₁⁻¹ * S₀).trace from hS₀.posSemidef.trace_sqrt_mul_mul_sqrt S₁⁻¹]
  have hM_det : M.det = S₁⁻¹.det * S₀.det := by
    dsimp [M, R]
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ S₁⁻¹.det, mul_assoc, ← Matrix.det_mul, hR_sq]
  have hM_log : Real.log M.det.re = Real.log S₀.det.re - Real.log S₁.det.re := by
    have hM_eq_c : M.det = (((S₁.det.re)⁻¹ * S₀.det.re : ℝ) : ℂ) := by
      calc M.det = (S₁.det)⁻¹ * S₀.det := by
            rw [hM_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        _ = ((S₁.det.re : ℂ))⁻¹ * (S₀.det.re : ℂ) := by
            rw [Matrix.ofReal_det_re_of_isHermitian hS₁.isHermitian,
              Matrix.ofReal_det_re_of_isHermitian hS₀.isHermitian]
        _ = (((S₁.det.re)⁻¹ * S₀.det.re : ℝ) : ℂ) := by push_cast; rfl
    rw [show M.det.re = (S₁.det.re)⁻¹ * S₀.det.re by rw [hM_eq_c, Complex.ofReal_re],
      Real.log_mul (inv_pos.mpr hS₁.det_re_pos).ne' hS₀.det_re_pos.ne',
      Real.log_inv]; ring
  have hM_eq : M = 1 ↔ S₁ = S₀ := by
    let _ : Invertible S₀ := hS₀.isUnit.invertible
    let _ : Invertible S₁ := hS₁.isUnit.invertible
    let _ : Invertible R := hR_unit.invertible
    refine ⟨fun hM1 ↦ ?_, fun hEq ↦ ?_⟩
    · have hSRS : S₀ * S₁⁻¹ * S₀ = S₀ := by
        calc S₀ * S₁⁻¹ * S₀ = R * (R * S₁⁻¹ * R) * R := by rw [← hR_sq]; simp [Matrix.mul_assoc]
          _ = S₀ := by rw [show R * S₁⁻¹ * R = M from rfl, hM1, Matrix.mul_one, hR_sq]
      have hinv_S : S₁⁻¹ * S₀ = 1 := by
        calc S₁⁻¹ * S₀ = S₀⁻¹ * (S₀ * S₁⁻¹ * S₀) := by
              simp [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible]
          _ = 1 := by rw [hSRS, Matrix.inv_mul_of_invertible]
      calc S₁ = S₁ * (S₁⁻¹ * S₀) := by rw [hinv_S, Matrix.mul_one]
        _ = S₀ := by rw [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
    · subst hEq
      have hSinv : S₁⁻¹ = R⁻¹ * R⁻¹ := by rw [← hR_sq, Matrix.mul_inv_rev]
      calc M = R * (R⁻¹ * R⁻¹) * R := by rw [← hSinv]
        _ = (R * R⁻¹) * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, one_mul]
  exact ⟨hM_pd, hM_tr, hM_log, hM_eq⟩

/-- **Global minimization of the Gaussian scatter M-estimator objective**: when
`Y.sampleCovariance.PosDef`, `Y.sampleCovariance` minimizes the Gaussian objective over all
positive-definite matrices `S`. -/
theorem scatterMObjective_gaussScatterLoss_le {Y : Matrix ι κ ℂ}
    (hY : Y.sampleCovariance.PosDef) {S : Matrix ι ι ℂ} (hS : S.PosDef) :
    scatterMObjective gaussScatterLoss 1 Y Y.sampleCovariance ≤
      scatterMObjective gaussScatterLoss 1 Y S := by
  let _ : Invertible Y.sampleCovariance := hY.isUnit.invertible
  obtain ⟨hM_pd, hM_tr, hM_log, _⟩ := gauss_sandwich_reduction hY hS
  have hbound := log_det_re_le_trace_re_sub_card hM_pd
  rw [scatterMObjective_gaussScatterLoss hY, scatterMObjective_gaussScatterLoss hS,
    Matrix.inv_mul_of_invertible, Matrix.trace_one, Complex.natCast_re]; linarith

/-- **Uniqueness of the Gaussian scatter M-estimator minimizer**: for positive-definite
`Y.sampleCovariance` and `S`, equality holds iff `S = Y.sampleCovariance`. -/
theorem scatterMObjective_gaussScatterLoss_eq_iff {Y : Matrix ι κ ℂ}
    (hY : Y.sampleCovariance.PosDef) {S : Matrix ι ι ℂ} (hS : S.PosDef) :
    scatterMObjective gaussScatterLoss 1 Y S =
        scatterMObjective gaussScatterLoss 1 Y Y.sampleCovariance ↔ S = Y.sampleCovariance := by
  let _ : Invertible Y.sampleCovariance := hY.isUnit.invertible
  refine ⟨fun heq ↦ ?_, fun hEq ↦ by rw [hEq]⟩
  by_contra hne
  obtain ⟨hM_pd, hM_tr, hM_log, hM_eq⟩ := gauss_sandwich_reduction hY hS
  have hlt := log_det_re_lt_trace_re_sub_card hM_pd (fun h1 ↦ hne (hM_eq.mp h1))
  rw [scatterMObjective_gaussScatterLoss hS, scatterMObjective_gaussScatterLoss hY,
    Matrix.inv_mul_of_invertible, Matrix.trace_one, Complex.natCast_re] at heq; linarith

private lemma smul_inv_of_isUnit {S : Matrix ι ι ℂ} (hS : IsUnit S) {α : ℝ} (hα : 0 < α) :
    ((α : ℂ) • S)⁻¹ = ((α⁻¹ : ℝ) : ℂ) • S⁻¹ := by
  let _ : Invertible S := hS.invertible
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hα.ne', Complex.ofReal_one, one_smul, Matrix.mul_inv_of_invertible]

private lemma re_quadForm_smul_inv {S : Matrix ι ι ℂ} (hS : IsUnit S) {α : ℝ} (hα : 0 < α)
    (y : ι → ℂ) : (star y ⬝ᵥ ((α : ℂ) • S)⁻¹ *ᵥ y).re = α⁻¹ * (star y ⬝ᵥ S⁻¹ *ᵥ y).re := by
  rw [smul_inv_of_isUnit hS hα, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- **Scale invariance of Tyler's M-estimator objective**: for `0 < Fintype.card κ`, `S.PosDef`,
`0 < α`, and nonzero columns, scaling `S` by `α` leaves the Tyler objective unchanged. -/
theorem scatterMObjective_tylerScatterLoss_smul {Y : Matrix ι κ ℂ} {S : Matrix ι ι ℂ}
    (hκ : 0 < Fintype.card κ) (hS : S.PosDef) {α : ℝ} (hα : 0 < α)
    (hY : ∀ ℓ, (fun i ↦ Y i ℓ) ≠ 0) :
    scatterMObjective (tylerScatterLoss (Fintype.card ι)) 1 Y ((α : ℂ) • S) =
      scatterMObjective (tylerScatterLoss (Fintype.card ι)) 1 Y S := by
  have hcast : (α : ℂ) • S = α • S := by ext i j; simp [Complex.real_smul]
  have hαS_real : (α • S).PosDef := hS.smul hα
  have hαS : ((α : ℂ) • S).PosDef := hcast ▸ hαS_real
  rw [scatterMObjective_eq_add_log_det hαS, scatterMObjective_eq_add_log_det hS, mul_one]
  have hterm : ∀ ℓ : κ,
      tylerScatterLoss (Fintype.card ι)
          ((star (fun i ↦ Y i ℓ) ⬝ᵥ ((α : ℂ) • S)⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) =
        tylerScatterLoss (Fintype.card ι)
            ((star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) -
          (Fintype.card ι : ℝ) * Real.log α := fun ℓ ↦ by
    have hy_pos : 0 < (star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re :=
      hS.inv.re_dotProduct_pos (hY ℓ)
    rw [tylerScatterLoss_apply, tylerScatterLoss_apply, re_quadForm_smul_inv hS.isUnit hα,
      Real.log_mul (inv_pos.mpr hα).ne' hy_pos.ne', Real.log_inv]; ring
  have hquad_sum :
      ∑ ℓ : κ, tylerScatterLoss (Fintype.card ι)
          ((star (fun i ↦ Y i ℓ) ⬝ᵥ ((α : ℂ) • S)⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) =
        (∑ ℓ : κ, tylerScatterLoss (Fintype.card ι)
          ((star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re)) -
          (Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) * Real.log α) := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdet_log :
      Real.log ((α : ℂ) • S).det.re = Real.log S.det.re + (Fintype.card ι : ℝ) * Real.log α := by
    have hSdet := (Matrix.ofReal_det_re_of_isHermitian hS.isHermitian).symm
    have hdet_c : ((α : ℂ) • S).det = ((α ^ Fintype.card ι * S.det.re : ℝ) : ℂ) := by
      calc ((α : ℂ) • S).det = (α : ℂ) ^ Fintype.card ι * S.det := Matrix.det_smul _ _
        _ = ((α ^ Fintype.card ι : ℝ) : ℂ) * (S.det.re : ℂ) := by
            rw [← Complex.ofReal_pow, ← hSdet]
        _ = ((α ^ Fintype.card ι * S.det.re : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
    have hre : ((α : ℂ) • S).det.re = α ^ Fintype.card ι * S.det.re := by
      rw [hdet_c, Complex.ofReal_re]
    rw [hre, Real.log_mul (pow_pos hα _).ne' hS.det_re_pos.ne', Real.log_pow]; ring
  have hκ0 : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
  rw [hquad_sum, hdet_log, mul_sub, ← mul_assoc, inv_mul_cancel₀ hκ0, one_mul]; ring

/-- Positivity of `tylerConsistencyFactor Y S` when `0 < card ι`, `0 < card κ`, `S.PosDef`,
and every observation column is nonzero. -/
theorem tylerConsistencyFactor_pos (hι : 0 < Fintype.card ι) (hκ : 0 < Fintype.card κ)
    (Y : Matrix ι κ ℂ) {S : Matrix ι ι ℂ} (hS : S.PosDef) (hY : ∀ ℓ, (fun i ↦ Y i ℓ) ≠ 0) :
    0 < tylerConsistencyFactor Y S := by
  have : Nonempty κ := Fintype.card_pos_iff.mp hκ
  rw [tylerConsistencyFactor_def]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hκ))
    (Finset.sum_pos (fun ℓ _ ↦ ?_) Finset.univ_nonempty)
  rw [tylerScatterWeight_apply]
  exact div_pos (Nat.cast_pos.mpr hι) (hS.inv.re_dotProduct_pos (hY ℓ))

/-- Scaling law `tylerConsistencyFactor Y ((α : ℂ) • S) = α * tylerConsistencyFactor Y S`
for `0 < α`. -/
theorem tylerConsistencyFactor_smul (Y : Matrix ι κ ℂ) {S : Matrix ι ι ℂ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) :
    tylerConsistencyFactor Y ((α : ℂ) • S) = α * tylerConsistencyFactor Y S := by
  rw [tylerConsistencyFactor_def, tylerConsistencyFactor_def]
  have hterm : ∀ ℓ : κ,
      tylerScatterWeight (Fintype.card ι)
          ((star (fun i ↦ Y i ℓ) ⬝ᵥ ((α : ℂ) • S)⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) =
        α * tylerScatterWeight (Fintype.card ι)
          ((star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) := fun ℓ ↦ by
    rw [tylerScatterWeight_apply, tylerScatterWeight_apply, re_quadForm_smul_inv hS.isUnit hα]
    by_cases hq : (star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re = 0
    · simp [hq]
    · field_simp [hα.ne', hq]
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Scale invariance of normalized Tyler weights under `S ↦ (α : ℂ) • S` (`α > 0`). -/
theorem tylerNormalizedWeight_smul (Y : Matrix ι κ ℂ) {S : Matrix ι ι ℂ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) (ℓ : κ) :
    tylerScatterWeight (Fintype.card ι)
        ((star (fun i ↦ Y i ℓ) ⬝ᵥ ((α : ℂ) • S)⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) /
        tylerConsistencyFactor Y ((α : ℂ) • S) =
      tylerScatterWeight (Fintype.card ι)
        ((star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) /
        tylerConsistencyFactor Y S := by
  rw [tylerConsistencyFactor_smul Y hS hα, tylerScatterWeight_apply, tylerScatterWeight_apply,
    re_quadForm_smul_inv hS.isUnit hα]
  by_cases hq : (star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re = 0
  · simp [hq]
  · field_simp [hα.ne', hq]

/-- Scale invariance of the weighted SCM with normalized Tyler weights under `S ↦ (α : ℂ) • S`. -/
theorem weightedSampleCovMatrix_tylerNormalized_smul [DecidableEq κ] (Y : Matrix ι κ ℂ)
    {S : Matrix ι ι ℂ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) :
    weightedSampleCovMatrix Y
        (fun ℓ ↦ tylerScatterWeight (Fintype.card ι)
            ((star (fun i ↦ Y i ℓ) ⬝ᵥ ((α : ℂ) • S)⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) /
          tylerConsistencyFactor Y ((α : ℂ) • S)) =
      weightedSampleCovMatrix Y
        (fun ℓ ↦ tylerScatterWeight (Fintype.card ι)
            ((star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) /
          tylerConsistencyFactor Y S) := by
  congr 1; funext ℓ; exact tylerNormalizedWeight_smul Y hS hα ℓ

/-- Sample-mean normalization of the normalized Tyler weights: when `0 < Fintype.card ι`,
`0 < Fintype.card κ`, `S.PosDef`, and every column of `Y` is nonzero, the average over `κ` of
`u_Tyler(Re (y_ℓᴴ S⁻¹ y_ℓ)) / tylerConsistencyFactor Y S` equals `1`. -/
theorem mean_tylerNormalizedWeight_eq_one {Y : Matrix ι κ ℂ} {S : Matrix ι ι ℂ}
    (hι : 0 < Fintype.card ι) (hκ : 0 < Fintype.card κ) (hS : S.PosDef)
    (hY : ∀ ℓ, (fun i ↦ Y i ℓ) ≠ 0) :
    (Fintype.card κ : ℝ)⁻¹ *
      ∑ ℓ : κ, tylerScatterWeight (Fintype.card ι)
          ((star (fun i ↦ Y i ℓ) ⬝ᵥ S⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) /
        tylerConsistencyFactor Y S = 1 := by
  have hb : tylerConsistencyFactor Y S ≠ 0 := (tylerConsistencyFactor_pos hι hκ Y hS hY).ne'
  rw [← Finset.sum_div, ← mul_div_assoc, ← tylerConsistencyFactor_def, div_self hb]

end GaussAndTyler

end ProbabilityTheory

/-! ### 2. Complex Hermitian Matrix Calculus and Jaffer's Necessary Condition -/

namespace Matrix

section OperatorNorm

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_matrix_add_smul {ι : Type*} [Finite ι] (A H : Matrix ι ι ℂ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A + (t : ℂ) • H) H t₀ := by
  have := Fintype.ofFinite ι
  rw [show (fun t : ℝ ↦ A + (t : ℂ) • H) = fun t : ℝ ↦ A + t • H by
    ext t i j; simp [Complex.real_smul]]
  exact HasDerivAt.const_add A (by simpa only [one_smul] using (hasDerivAt_id' t₀).smul_const H)

private lemma hasDerivAt_inv_add_smul_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A H : Matrix ι ι ℂ) (t₀ : ℝ) (hA : IsUnit (A + (t₀ : ℂ) • H)) :
    HasDerivAt (fun t : ℝ ↦ (A + (t : ℂ) • H)⁻¹)
      (-(A + (t₀ : ℂ) • H)⁻¹ * H * (A + (t₀ : ℂ) • H)⁻¹) t₀ := by
  obtain ⟨u, hu⟩ := hA
  have hinv := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t₀
    (hasDerivAt_matrix_add_smul A H t₀) hu
  have hfun : (Ring.inverse ∘ fun t : ℝ ↦ A + (t : ℂ) • H) = fun t : ℝ ↦ (A + (t : ℂ) • H)⁻¹ := by
    ext t i j; rw [Function.comp_apply, ← Matrix.nonsing_inv_eq_ringInverse]
  rw [hfun] at hinv; refine hinv.congr_deriv ?_
  have hu_inv : (↑u⁻¹ : Matrix ι ι ℂ) = (A + (t₀ : ℂ) • H)⁻¹ := by
    rw [← Ring.inverse_unit u, hu, ← Matrix.nonsing_inv_eq_ringInverse]
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hu_inv, neg_mul]

/-- Directional derivative of matrix inversion `t ↦ (S₀ + (t : ℂ) • H)⁻¹` at `t = 0` for
positive-definite `S₀`. -/
theorem hasDerivAt_inv_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₀ : Matrix ι ι ℂ} (hS₀ : S₀.PosDef) (H : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℝ ↦ (S₀ + (t : ℂ) • H)⁻¹) (-S₀⁻¹ * H * S₀⁻¹) 0 := by
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using
    hasDerivAt_inv_add_smul_at S₀ H 0 (by simpa using hS₀.isUnit)

private noncomputable def quadFormReCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℂ) :
    Matrix ι ι ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ (star y ⬝ᵥ M *ᵥ y).re
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
    (∑ i : ι, ∑ j : ι, ‖y i‖ * ‖y j‖) fun M ↦ by
      calc ‖(star y ⬝ᵥ M *ᵥ y).re‖ ≤ ‖star y ⬝ᵥ M *ᵥ y‖ := Complex.abs_re_le_norm _
        _ = ‖∑ i : ι, ∑ j : ι, star y i * (M i j * y j)‖ := by
            simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ ≤ ∑ i : ι, ∑ j : ι, ‖star y i * (M i j * y j)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ i : ι, ∑ j : ι, (‖y i‖ * ‖y j‖) * ‖M‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              have hle := Matrix.norm_apply_le_linfty_opNorm M i j
              calc ‖star y i * (M i j * y j)‖ = (‖y i‖ * ‖y j‖) * ‖M i j‖ := by
                    rw [norm_mul, norm_mul, Pi.star_apply, norm_star]; ring
                _ ≤ (‖y i‖ * ‖y j‖) * ‖M‖ := by gcongr
        _ = (∑ i : ι, ∑ j : ι, ‖y i‖ * ‖y j‖) * ‖M‖ := by simp [Finset.sum_mul]

private lemma hasDerivAt_quadForm_inv_add_smul_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₀ : Matrix ι ι ℂ} (hS₀ : S₀.PosDef) (H : Matrix ι ι ℂ) (y : ι → ℂ) :
    HasDerivAt (fun t : ℝ ↦ (star y ⬝ᵥ (S₀ + (t : ℂ) • H)⁻¹ *ᵥ y).re)
      (-(star y ⬝ᵥ (S₀⁻¹ * H * S₀⁻¹) *ᵥ y).re) 0 := by
  refine ((quadFormReCLM y).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_inv_add_smul hS₀ H)).congr_deriv ?_
  change (star y ⬝ᵥ (-S₀⁻¹ * H * S₀⁻¹) *ᵥ y).re = -(star y ⬝ᵥ (S₀⁻¹ * H * S₀⁻¹) *ᵥ y).re
  rw [neg_mul, neg_mul, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]

private lemma hasDerivAt_log_det_re_add_smul_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₀ : Matrix ι ι ℂ} (hS₀ : S₀.PosDef) (H : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (S₀ + (t : ℂ) • H).det.re) (S₀⁻¹ * H).trace.re 0 := by
  have hdet_ne : S₀.det ≠ 0 := fun h ↦ hS₀.det_re_pos.ne' (by rw [h, Complex.zero_re])
  have hd_det : HasFDerivAt (Matrix.det : Matrix ι ι ℂ → ℂ)
      (S₀.det • (⟨Matrix.traceLinearMap ι ℂ ℂ, continuous_id.matrix_trace⟩ :
        Matrix ι ι ℂ →L[ℂ] ℂ).comp (ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ) S₀⁻¹)) S₀ :=
    Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hdet_ne)
  have hd_det_real := (hd_det.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
    (hasDerivAt_matrix_add_smul S₀ H 0) (by simp only [Complex.ofReal_zero, zero_smul, add_zero])
  have hd_re : HasDerivAt (fun t : ℝ ↦ (S₀ + (t : ℂ) • H).det.re)
      (S₀.det.re * (S₀⁻¹ * H).trace.re) 0 := by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_det_real).congr_deriv ?_
    have hS₀det : (S₀.det.re : ℂ) = S₀.det := ofReal_det_re_of_isHermitian hS₀.isHermitian
    change (S₀.det * (S₀⁻¹ * H).trace).re = S₀.det.re * (S₀⁻¹ * H).trace.re
    conv_lhs => rw [← hS₀det, Complex.re_ofReal_mul]
  refine (hd_re.log (by simpa using hS₀.det_re_pos.ne')).congr_deriv ?_
  simp only [Complex.ofReal_zero, zero_smul, add_zero]
  exact mul_div_cancel_left₀ _ hS₀.det_re_pos.ne'

end OperatorNorm

/-- Directional derivative of `t ↦ Real.log (S₀ + (t : ℂ) • H).det.re` at `t = 0` for
positive-definite `S₀`. -/
theorem hasDerivAt_log_det_re_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₀ : Matrix ι ι ℂ} (hS₀ : S₀.PosDef) (H : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (S₀ + (t : ℂ) • H).det.re) (S₀⁻¹ * H).trace.re 0 :=
  hasDerivAt_log_det_re_add_smul_aux hS₀ H

/-- Directional derivative of `t ↦ -Real.log (S₀ + (t : ℂ) • H)⁻¹.det.re` at `t = 0` for
positive-definite `S₀` and Hermitian `H`. -/
theorem hasDerivAt_neg_log_det_inv_re_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₀ H : Matrix ι ι ℂ} (hS₀ : S₀.PosDef) (hH : H.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (S₀ + (t : ℂ) • H)⁻¹.det.re) (S₀⁻¹ * H).trace.re 0 := by
  let Ss : selfAdjoint (Matrix ι ι ℂ) := ⟨S₀, isHermitian_iff_isSelfAdjoint.mp hS₀.isHermitian⟩
  let Hs : selfAdjoint (Matrix ι ι ℂ) := ⟨H, isHermitian_iff_isSelfAdjoint.mp hH⟩
  let curve : ℝ → selfAdjoint (Matrix ι ι ℂ) := fun t ↦ Ss + t • Hs
  have hcont : Continuous curve :=
    continuous_induced_rng.mpr (show Continuous (fun t : ℝ ↦ S₀ + t • H) by fun_prop)
  have h0 : (curve 0 : Matrix ι ι ℂ).PosDef := by simpa [curve, Ss] using hS₀
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, (curve t : Matrix ι ι ℂ).PosDef :=
    ((Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := ι) (𝕜 := ℂ)).preimage hcont).mem_nhds h0
  refine (hasDerivAt_log_det_re_add_smul hS₀ H).congr_of_eventuallyEq (hmem.mono fun t ht ↦ ?_)
  exact PosDef.neg_log_det_inv_re (by simpa [curve, Ss, Hs, Complex.real_smul] using ht)

/-- Directional derivative of `t ↦ (star y ⬝ᵥ (S₀ + (t : ℂ) • H)⁻¹ *ᵥ y).re` at `t = 0` for
positive-definite `S₀`. -/
theorem hasDerivAt_quadForm_inv_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₀ : Matrix ι ι ℂ} (hS₀ : S₀.PosDef) (H : Matrix ι ι ℂ) (y : ι → ℂ) :
    HasDerivAt (fun t : ℝ ↦ (star y ⬝ᵥ (S₀ + (t : ℂ) • H)⁻¹ *ᵥ y).re)
      (-(star y ⬝ᵥ (S₀⁻¹ * H * S₀⁻¹) *ᵥ y).re) 0 :=
  hasDerivAt_quadForm_inv_add_smul_aux hS₀ H y

private lemma re_dotProduct_hermitian_mul_vecMulVec_mul {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (a y : ι → ℂ) :
    (star y ⬝ᵥ (M * Matrix.vecMulVec a (star a) * M) *ᵥ y).re = ‖star a ⬝ᵥ M *ᵥ y‖ ^ 2 := by
  have hmul : (M * Matrix.vecMulVec a (star a) * M) *ᵥ y = (star a ⬝ᵥ M *ᵥ y) • (M *ᵥ a) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.mulVec_smul]
  have hprod : star y ⬝ᵥ (M * Matrix.vecMulVec a (star a) * M) *ᵥ y =
      (star a ⬝ᵥ M *ᵥ y) * star (star a ⬝ᵥ M *ᵥ y) := by
    rw [hmul, dotProduct_smul, smul_eq_mul, hM.star_dotProduct_mulVec_comm a y]
  rw [hprod, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Rank-one Hermitian congruence identity at `S₀⁻¹`: for Hermitian `S₀ : Matrix ι ι ℂ`,
`(star y ⬝ᵥ (S₀⁻¹ * vecMulVec a (star a) * S₀⁻¹) *ᵥ y).re = ‖star a ⬝ᵥ S₀⁻¹ *ᵥ y‖ ^ 2`. -/
theorem re_dotProduct_inv_mul_vecMulVec_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₀ : Matrix ι ι ℂ} (hS₀ : S₀.IsHermitian) (a y : ι → ℂ) :
    (star y ⬝ᵥ (S₀⁻¹ * Matrix.vecMulVec a (star a) * S₀⁻¹) *ᵥ y).re =
      ‖star a ⬝ᵥ S₀⁻¹ *ᵥ y‖ ^ 2 := re_dotProduct_hermitian_mul_vecMulVec_mul hS₀.inv a y

end Matrix

namespace ProbabilityTheory

section JafferStationarity

private lemma re_trace_inv_mul_vecMulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (a : ι → ℂ) :
    (M * Matrix.vecMulVec a (star a)).trace.re = (star a ⬝ᵥ M *ᵥ a).re := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- **First-order directional derivative of `scatterMObjective`** along the rank-one Hermitian
perturbation `t ↦ S₀ + (t : ℂ) • vecMulVec a (star a)` at positive-definite `S₀` when `ρ` has
derivative `u` at each Mahalanobis distance `(star y_ℓ ⬝ᵥ S₀⁻¹ *ᵥ y_ℓ).re`. -/
theorem hasDerivAt_scatterMObjective_add_smul_vecMulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {ρ u : ℝ → ℝ} {b : ℝ} {Y : Matrix ι κ ℂ} {S₀ : Matrix ι ι ℂ}
    (hS₀ : S₀.PosDef) (a : ι → ℂ)
    (hρ : ∀ ℓ : κ,
      HasDerivAt ρ (u ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re))
        ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re)) :
    HasDerivAt
      (fun t : ℝ ↦ scatterMObjective ρ b Y (S₀ + (t : ℂ) • Matrix.vecMulVec a (star a)))
      ((star a ⬝ᵥ S₀⁻¹ *ᵥ a).re - ((Fintype.card κ : ℝ) * b)⁻¹ *
        ∑ ℓ : κ, ‖star a ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)‖ ^ 2 *
          u ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re)) 0 := by
  let H : Matrix ι ι ℂ := Matrix.vecMulVec a (star a)
  have hH_herm : H.IsHermitian := (Matrix.posSemidef_vecMulVec_self_star a).isHermitian
  have hterm : ∀ ℓ : κ,
      HasDerivAt (fun t : ℝ ↦ ρ ((star (fun i ↦ Y i ℓ) ⬝ᵥ (S₀ + (t : ℂ) • H)⁻¹ *ᵥ
        (fun i ↦ Y i ℓ)).re)) (-(‖star a ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)‖ ^ 2 *
          u ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re))) 0 := fun ℓ ↦ by
    refine ((hρ ℓ).comp_of_eq 0 (Matrix.hasDerivAt_quadForm_inv_add_smul hS₀ H (fun i ↦ Y i ℓ))
      (by simp)).congr_deriv ?_
    rw [Matrix.re_dotProduct_inv_mul_vecMulVec_mul_inv hS₀.isHermitian a (fun i ↦ Y i ℓ)]; ring
  have hscaled := (HasDerivAt.sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ hterm ℓ).const_mul
    (((Fintype.card κ : ℝ) * b)⁻¹)
  have hlog : HasDerivAt (fun t : ℝ ↦ -Real.log (S₀ + (t : ℂ) • H)⁻¹.det.re)
      (star a ⬝ᵥ S₀⁻¹ *ᵥ a).re 0 := by
    simpa only [H, re_trace_inv_mul_vecMulVec S₀⁻¹ a] using
      Matrix.hasDerivAt_neg_log_det_inv_re_add_smul hS₀ hH_herm
  refine ((hscaled.add hlog).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · simp only [scatterMObjective_def, Pi.add_apply, Finset.sum_apply, H, sub_eq_add_neg]
  · simp only [Finset.sum_neg_distrib, mul_neg]; ring

/-- The directional derivative of `scatterMObjective` along `vecMulVec a (star a)` equals
`(star a ⬝ᵥ S₀⁻¹ *ᵥ a).re - (star a ⬝ᵥ (S₀⁻¹ * R_Y * S₀⁻¹) *ᵥ a).re` for weighted SCM `R_Y`. -/
theorem scatterMObjective_deriv_eq_sub_weightedSampleCovMatrix {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (u : ℝ → ℝ) (b : ℝ) (Y : Matrix ι κ ℂ)
    {S₀ : Matrix ι ι ℂ} (hS₀ : S₀.IsHermitian) (a : ι → ℂ) :
    (star a ⬝ᵥ S₀⁻¹ *ᵥ a).re - ((Fintype.card κ : ℝ) * b)⁻¹ *
        ∑ ℓ : κ, ‖star a ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)‖ ^ 2 *
          u ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) =
      (star a ⬝ᵥ S₀⁻¹ *ᵥ a).re - (star a ⬝ᵥ (S₀⁻¹ * weightedSampleCovMatrix Y
        (fun ℓ ↦ u ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) / b) *
          S₀⁻¹) *ᵥ a).re := by
  let w : κ → ℝ := fun ℓ ↦ u ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) / b
  have hquad_R : (star a ⬝ᵥ (S₀⁻¹ * weightedSampleCovMatrix Y w * S₀⁻¹) *ᵥ a).re =
      (Fintype.card κ : ℝ)⁻¹ * ∑ ℓ : κ, w ℓ * ‖star a ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)‖ ^ 2 := by
    rw [weightedSampleCovMatrix_eq_inv_smul_sum_vecMulVec, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      show ((Fintype.card κ : ℂ)⁻¹) = (((Fintype.card κ : ℝ)⁻¹ : ℝ) : ℂ) by simp,
      Complex.re_ofReal_mul, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine congrArg _ (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    set y := fun i ↦ Y i ℓ
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul, Matrix.re_dotProduct_inv_mul_vecMulVec_mul_inv hS₀ y a,
      ← hS₀.inv.star_dotProduct_mulVec_comm a y, norm_star]
  rw [hquad_R]; congr 1; simp only [w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_inv, div_eq_mul_inv]; ring

/-- Equivalence characterizing vanishing of the directional derivative of `scatterMObjective`
along `vecMulVec a (star a)` at `t = 0` by Jaffer's necessary condition. -/
theorem deriv_scatterMObjective_add_smul_vecMulVec_eq_zero_iff {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] {ρ u : ℝ → ℝ} {b : ℝ} {Y : Matrix ι κ ℂ}
    {S₀ : Matrix ι ι ℂ} (hS₀ : S₀.PosDef) (a : ι → ℂ)
    (hρ : ∀ ℓ : κ,
      HasDerivAt ρ (u ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re))
        ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re)) :
    deriv (fun t : ℝ ↦ scatterMObjective ρ b Y (S₀ + (t : ℂ) • Matrix.vecMulVec a (star a))) 0 =
        0 ↔ (star a ⬝ᵥ S₀⁻¹ *ᵥ a).re = (star a ⬝ᵥ (S₀⁻¹ * weightedSampleCovMatrix Y
          (fun ℓ ↦ u ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) / b) *
            S₀⁻¹) *ᵥ a).re := by
  rw [(hasDerivAt_scatterMObjective_add_smul_vecMulVec hS₀ a hρ).deriv,
    scatterMObjective_deriv_eq_sub_weightedSampleCovMatrix u b Y hS₀.isHermitian a, sub_eq_zero]

/-- **Jaffer's necessary condition**: if `t ↦ scatterMObjective ρ b Y (S₀ + t • a aᴴ)` has a
local minimum at `t = 0` for positive-definite `S₀`, then
`(star a ⬝ᵥ S₀⁻¹ *ᵥ a).re = (star a ⬝ᵥ (S₀⁻¹ * R_Y * S₀⁻¹) *ᵥ a).re` for weighted SCM `R_Y`. -/
theorem jaffer_condition_of_isLocalMin {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {ρ u : ℝ → ℝ} {b : ℝ} {Y : Matrix ι κ ℂ} {S₀ : Matrix ι ι ℂ}
    (hS₀ : S₀.PosDef) (a : ι → ℂ)
    (hρ : ∀ ℓ : κ,
      HasDerivAt ρ (u ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re))
        ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re))
    (hmin : IsLocalMin
      (fun t : ℝ ↦ scatterMObjective ρ b Y (S₀ + (t : ℂ) • Matrix.vecMulVec a (star a))) 0) :
    (star a ⬝ᵥ S₀⁻¹ *ᵥ a).re = (star a ⬝ᵥ (S₀⁻¹ * weightedSampleCovMatrix Y
      (fun ℓ ↦ u ((star (fun i ↦ Y i ℓ) ⬝ᵥ S₀⁻¹ *ᵥ (fun i ↦ Y i ℓ)).re) / b) * S₀⁻¹) *ᵥ a).re :=
  (deriv_scatterMObjective_add_smul_vecMulVec_eq_zero_iff hS₀ a hρ).mp
    ((hasDerivAt_scatterMObjective_add_smul_vecMulVec hS₀ a hρ).deriv.trans
      (hmin.hasDerivAt_eq_zero (hasDerivAt_scatterMObjective_add_smul_vecMulVec hS₀ a hρ)))

end JafferStationarity

end ProbabilityTheory
