module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.InformationTheory.Entropy.GaussianBottleneck
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Convex.Majorization
import PaperLib.Analysis.Matrix.AscendingWeyl
import PaperLib.Analysis.Matrix.BhatiaDavis
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Variational Theory of the Gaussian Information Bottleneck: Spectral Optimality

Canonical spectral solver, water-filling projection `gaussianIBOptProj`, phase transitions and
exact rank characterization, first-order stationarity, global variational optimality across
arbitrary output dimensions via Fiedler's determinant inequality, closed-form rate--information
formulas, and concrete two-dimensional phase-transition witnesses for the Gaussian Information
Bottleneck (Chechik, Globerson, Tishby, and Weiss, *Journal of Machine Learning Research* 6
(2005), 165--188) under standard Lean axioms, building on
`PaperLib.InformationTheory.Entropy.GaussianBottleneck`.

## References

* Parinaz Farajiparvar, Ahmad Beirami, Matthew Nokleby, *Information Bottleneck Methods for
  Distributed Learning*, arXiv:1810.11499 (2018) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Real Set
open scoped BigOperators Matrix MatrixOrder

namespace InformationTheory

/-! ### 1. Canonical Whitened Spectral Solver -/

section SpectralSolver

private lemma posDef_cfcSqrt_and_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).PosDef ∧ ((CFC.sqrt S)⁻¹).PosDef ∧ (CFC.sqrt S)ᵀ = CFC.sqrt S ∧
      ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ ∧ CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 ∧
      (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 := by
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hdet : (CFC.sqrt S).det ≠ 0 := fun h0 ↦ by
    have h := hS.det_pos
    rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.det_mul, h0, mul_zero] at h
    exact lt_irrefl 0 h
  have hpd := hpsd.posDef_iff_det_ne_zero.mpr hdet; have hu := isUnit_iff_ne_zero.mpr hdet
  exact ⟨hpd, hpd.inv,
    by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hpd.isHermitian.eq],
    by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hpd.inv.isHermitian.eq],
    Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

private lemma inv_cfcSqrt_mul_self_mul_inv_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹ = 1 := by
  obtain ⟨_, _, _, _, hmul_inv, hinv_mul⟩ := posDef_cfcSqrt_and_inv hS
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  calc (CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹
      = ((CFC.sqrt S)⁻¹ * (CFC.sqrt S * CFC.sqrt S)) * (CFC.sqrt S)⁻¹ := by
        conv_lhs => arg 1; arg 2; rw [← hsq]
    _ = ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * (CFC.sqrt S * (CFC.sqrt S)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hinv_mul, hmul_inv, Matrix.one_mul]

private lemma gaussianIBScale_sq {β lam normSq : ℝ} (hlam : 0 < lam) (hnorm : 0 < normSq)
    (hact : 1 < β * (1 - lam)) :
    (gaussianIBScale β lam normSq) ^ 2 = (β * (1 - lam) - 1) / (lam * normSq) := by
  rw [gaussianIBScale_of_lt hact]
  exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hact.le) (mul_pos hlam hnorm).le)

/-- Whitened conditional covariance matrix `Σ_U^(-1/2) * Σ_UY * Σ_U^(-1/2)`. -/
def gaussianIBSymMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (covU covUY : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt covU)⁻¹ * covUY * (CFC.sqrt covU)⁻¹

theorem gaussianIBSymMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (covU covUY : Matrix ι ι ℝ) :
    gaussianIBSymMatrix covU covUY = (CFC.sqrt covU)⁻¹ * covUY * (CFC.sqrt covU)⁻¹ := by
  dsimp [gaussianIBSymMatrix]

/-- Zero conditional covariance yields `gaussianIBSymMatrix covU 0 = 0`. -/
@[simp, grind =] theorem gaussianIBSymMatrix_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (covU : Matrix ι ι ℝ) : gaussianIBSymMatrix covU 0 = 0 := by
  simp [gaussianIBSymMatrix_def]

/-- Positive definiteness of `gaussianIBSymMatrix covU covUY`. -/
theorem posDef_gaussianIBSymMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef) (hUY : covUY.PosDef) :
    (gaussianIBSymMatrix covU covUY).PosDef := by
  obtain ⟨_, _, _, htr_inv, _, hinv_mul⟩ := posDef_cfcSqrt_and_inv hU
  have hinj : Function.Injective (fun v : ι → ℝ ↦ v ᵥ* (CFC.sqrt covU)⁻¹) := fun x y hxy ↦ by
    simpa only [Matrix.vecMul_vecMul, hinv_mul, Matrix.vecMul_one] using
      congrArg (fun w ↦ w ᵥ* CFC.sqrt covU) hxy
  simpa only [gaussianIBSymMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    htr_inv] using hUY.mul_mul_conjTranspose_same hinj

/-- Ascending eigenvalues `0 < λ_0 ≤ ... ≤ λ_{n-1}` of `gaussianIBSymMatrix covU covUY`. -/
def gaussianIBEigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef) (hUY : covUY.PosDef) :
    Fin (Fintype.card ι) → ℝ :=
  Matrix.IsHermitian.eigenvaluesInc (posDef_gaussianIBSymMatrix hU hUY).isHermitian

theorem gaussianIBEigenvalues_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef) (hUY : covUY.PosDef) :
    gaussianIBEigenvalues hU hUY =
      Matrix.IsHermitian.eigenvaluesInc (posDef_gaussianIBSymMatrix hU hUY).isHermitian := by
  dsimp [gaussianIBEigenvalues]

/-- Equal covariances give unit whitened eigenvalues `gaussianIBEigenvalues hU hU i = 1`. -/
@[simp, grind =] theorem gaussianIBEigenvalues_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {covU : Matrix ι ι ℝ} (hU : covU.PosDef) (i : Fin (Fintype.card ι)) :
    gaussianIBEigenvalues hU hU i = 1 := by
  have h1 : gaussianIBSymMatrix covU covU = 1 := by
    rw [gaussianIBSymMatrix_def, inv_cfcSqrt_mul_self_mul_inv_cfcSqrt hU]
  let hM : (gaussianIBSymMatrix covU covU).IsHermitian :=
    (posDef_gaussianIBSymMatrix hU hU).isHermitian
  have h1_herm : (1 : Matrix ι ι ℝ).IsHermitian := Matrix.PosDef.one.isHermitian
  rw [gaussianIBEigenvalues_def, congrFun (hM.eigenvaluesInc_congr h1 h1_herm) i,
    h1_herm.eigenvaluesInc_one i]

/-- Monotonicity of `gaussianIBEigenvalues hU hUY`. -/
theorem monotone_gaussianIBEigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef) (hUY : covUY.PosDef) :
    Monotone (gaussianIBEigenvalues hU hUY) := by
  rw [gaussianIBEigenvalues_def]
  exact Matrix.IsHermitian.eigenvaluesInc_mono (posDef_gaussianIBSymMatrix hU hUY).isHermitian

/-- Strict positivity `0 < gaussianIBEigenvalues hU hUY i`. -/
theorem gaussianIBEigenvalues_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef) (hUY : covUY.PosDef)
    (i : Fin (Fintype.card ι)) : 0 < gaussianIBEigenvalues hU hUY i := by
  rw [gaussianIBEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_def,
    ← (posDef_gaussianIBSymMatrix hU hUY).isHermitian.eigenvalues_apply_equivOfCardEq]
  exact (posDef_gaussianIBSymMatrix hU hUY).eigenvalues_pos _

private lemma one_sub_gaussianIBSymMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef) :
    1 - gaussianIBSymMatrix covU covUY =
      (CFC.sqrt covU)⁻¹ * (covU - covUY) * ((CFC.sqrt covU)⁻¹)ᵀ := by
  obtain ⟨_, _, _, htr_inv, _, _⟩ := posDef_cfcSqrt_and_inv hU
  rw [htr_inv, gaussianIBSymMatrix_def, Matrix.mul_sub, Matrix.sub_mul,
    inv_cfcSqrt_mul_self_mul_inv_cfcSqrt hU]

private lemma eigenvaluesInc_one_sub_gaussianIBSymMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef) (hUY : covUY.PosDef)
    (h1M : (1 - gaussianIBSymMatrix covU covUY).IsHermitian) (i : Fin (Fintype.card ι)) :
    h1M.eigenvaluesInc i.rev = 1 - 1 * gaussianIBEigenvalues hU hUY i := by
  let hM : (gaussianIBSymMatrix covU covUY).IsHermitian :=
    (posDef_gaussianIBSymMatrix hU hUY).isHermitian
  have hsub := hM.smul_one_sub_smul_real 1 1
  rw [congrFun (h1M.eigenvaluesInc_congr (by simp :
      1 - gaussianIBSymMatrix covU covUY =
        (1 : ℝ) • 1 - (1 : ℝ) • gaussianIBSymMatrix covU covUY) hsub) i.rev,
    hM.eigenvaluesInc_smul_one_sub_real_of_nonneg 1 zero_le_one hsub i.rev, Fin.rev_rev,
    gaussianIBEigenvalues_def]

/-- Upper bound `gaussianIBEigenvalues hU hUY i ≤ 1` when `(covU - covUY).PosSemidef`. -/
theorem gaussianIBEigenvalues_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef) (hUY : covUY.PosDef)
    (hdiff : (covU - covUY).PosSemidef) (i : Fin (Fintype.card ι)) :
    gaussianIBEigenvalues hU hUY i ≤ 1 := by
  have h1M : (1 - gaussianIBSymMatrix covU covUY).PosSemidef := by
    rw [one_sub_gaussianIBSymMatrix hU]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiff.mul_mul_conjTranspose_same (CFC.sqrt covU)⁻¹
  linarith [eigenvaluesInc_one_sub_gaussianIBSymMatrix hU hUY h1M.isHermitian i,
    h1M.eigenvaluesInc_nonneg i.rev]

/-- Strict upper bound `gaussianIBEigenvalues hU hUY i < 1` when `(covU - covUY).PosDef`. -/
theorem gaussianIBEigenvalues_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef) (hUY : covUY.PosDef)
    (hdiff : (covU - covUY).PosDef) (i : Fin (Fintype.card ι)) :
    gaussianIBEigenvalues hU hUY i < 1 := by
  obtain ⟨_, _, _, _, _, hinv_mul⟩ := posDef_cfcSqrt_and_inv hU
  have hinj : Function.Injective (fun v : ι → ℝ ↦ v ᵥ* (CFC.sqrt covU)⁻¹) := fun x y hxy ↦ by
    simpa only [Matrix.vecMul_vecMul, hinv_mul, Matrix.vecMul_one] using
      congrArg (fun w ↦ w ᵥ* CFC.sqrt covU) hxy
  have h1M : (1 - gaussianIBSymMatrix covU covUY).PosDef := by
    rw [one_sub_gaussianIBSymMatrix hU]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiff.mul_mul_conjTranspose_same hinj
  let h1M_herm : (1 - gaussianIBSymMatrix covU covUY).IsHermitian := h1M.isHermitian
  have hpos : 0 < h1M_herm.eigenvaluesInc i.rev := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, ← h1M_herm.eigenvalues_apply_equivOfCardEq]
    exact h1M.eigenvalues_pos _
  linarith [eigenvaluesInc_one_sub_gaussianIBSymMatrix hU hUY h1M_herm i]

/-- Monotonicity of critical thresholds `gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i)`. -/
theorem monotone_gaussianIBCritBeta_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef) (hUY : covUY.PosDef)
    (hdiff : (covU - covUY).PosDef) :
    Monotone (fun i ↦ gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i)) := fun _ j hij ↦ by
  simp only [gaussianIBCritBeta_def]
  exact inv_anti₀ (sub_pos.mpr (gaussianIBEigenvalues_lt_one hU hUY hdiff j))
    (sub_le_sub_left (monotone_gaussianIBEigenvalues hU hUY hij) 1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def gaussianIBOrthoMatrix {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) : Matrix (Fin (Fintype.card ι)) ι ℝ :=
  let hM : (gaussianIBSymMatrix covU covUY).IsHermitian :=
    (posDef_gaussianIBSymMatrix hU hUY).isHermitian
  let U0 : Matrix ι ι ℝ := (hM.eigenvectorUnitary : _)
  Matrix.of fun i j ↦ U0 j (((Equiv.ofBijective Fin.rev Fin.rev_bijective).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))) i)

private lemma gaussianIBOrthoMatrix_properties {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) :
    let Q := gaussianIBOrthoMatrix hU hUY
    Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
      Q * gaussianIBSymMatrix covU covUY * Qᵀ =
        Matrix.diagonal (gaussianIBEigenvalues hU hUY) := by
  dsimp only [gaussianIBOrthoMatrix]
  let hM : (gaussianIBSymMatrix covU covUY).IsHermitian :=
    (posDef_gaussianIBSymMatrix hU hUY).isHermitian
  set U0 : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
  set e : Fin (Fintype.card ι) ≃ ι :=
    (Equiv.ofBijective Fin.rev Fin.rev_bijective).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))
  set Q : Matrix (Fin (Fintype.card ι)) ι ℝ := Matrix.of fun i j ↦ U0 j (e i)
  have hU0s : star U0 = U0ᵀ := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hmulT : U0 * U0ᵀ = 1 := by rw [← hU0s]; exact Unitary.coe_mul_star_self _
  have hTmul : U0ᵀ * U0 = 1 := by rw [← hU0s]; exact Unitary.coe_star_mul_self _
  have hdiag : U0ᵀ * gaussianIBSymMatrix covU covUY * U0 = Matrix.diagonal hM.eigenvalues := by
    have h0 := hM.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [U0, Unitary.conjStarAlgAut_star_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using h0
  refine ⟨funext fun i ↦ funext fun k ↦ ?_, funext fun j ↦ funext fun l ↦ ?_,
    funext fun i ↦ funext fun k ↦ ?_⟩
  · simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.injective.eq_iff]
      using congrFun (congrFun hTmul (e i)) (e k)
  · have h1 := congrFun (congrFun hmulT j) l
    rw [Matrix.mul_apply, ← e.sum_comp (fun x : ι ↦ U0 j x * U0ᵀ x l)] at h1
    simpa [Q, Matrix.mul_apply, Matrix.transpose_apply] using h1
  · have heig : hM.eigenvalues (e i) = gaussianIBEigenvalues hU hUY i := by
      change hM.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i.rev) = _
      rw [hM.eigenvalues_apply_equivOfCardEq, gaussianIBEigenvalues_def,
        Matrix.IsHermitian.eigenvaluesInc_def]
    simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      e.injective.eq_iff, heig] using congrFun (congrFun hdiag (e i)) (e k)

/-- Canonical `covU`-orthonormal left eigenmatrix `Q * (CFC.sqrt covU)⁻¹`. -/
def gaussianIBLeftEigenmatrix {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) : Matrix (Fin (Fintype.card ι)) ι ℝ :=
  gaussianIBOrthoMatrix hU hUY * (CFC.sqrt covU)⁻¹

/-- `V * covU * Vᵀ = 1` for `V = gaussianIBLeftEigenmatrix hU hUY`. -/
@[simp, grind =] theorem gaussianIBLeftEigenmatrix_mul_cov_mul_transpose
    {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef) (hUY : covUY.PosDef) :
    gaussianIBLeftEigenmatrix hU hUY * covU * (gaussianIBLeftEigenmatrix hU hUY)ᵀ = 1 := by
  obtain ⟨_, _, _, htr_inv, _, _⟩ := posDef_cfcSqrt_and_inv hU
  obtain ⟨hQQT, _, _⟩ := gaussianIBOrthoMatrix_properties hU hUY
  calc gaussianIBLeftEigenmatrix hU hUY * covU * (gaussianIBLeftEigenmatrix hU hUY)ᵀ
      = gaussianIBOrthoMatrix hU hUY * ((CFC.sqrt covU)⁻¹ * covU * (CFC.sqrt covU)⁻¹) *
          (gaussianIBOrthoMatrix hU hUY)ᵀ := by
        dsimp only [gaussianIBLeftEigenmatrix]
        simp only [Matrix.transpose_mul, htr_inv, Matrix.mul_assoc]
    _ = 1 := by rw [inv_cfcSqrt_mul_self_mul_inv_cfcSqrt hU, Matrix.mul_one]; exact hQQT

/-- `V * covUY * Vᵀ = diagonal λ` for `V = gaussianIBLeftEigenmatrix hU hUY`. -/
@[simp, grind =] theorem gaussianIBLeftEigenmatrix_mul_condCov_mul_transpose
    {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef) (hUY : covUY.PosDef) :
    gaussianIBLeftEigenmatrix hU hUY * covUY * (gaussianIBLeftEigenmatrix hU hUY)ᵀ =
      Matrix.diagonal (gaussianIBEigenvalues hU hUY) := by
  obtain ⟨_, _, _, htr_inv, _, _⟩ := posDef_cfcSqrt_and_inv hU
  obtain ⟨_, _, hQMQT⟩ := gaussianIBOrthoMatrix_properties hU hUY
  dsimp only [gaussianIBLeftEigenmatrix]
  simpa only [gaussianIBSymMatrix_def, Matrix.transpose_mul, htr_inv, Matrix.mul_assoc] using
    hQMQT

/-- Row normalization `v_i ⬝ᵥ (covU *ᵥ v_i) = 1` for `gaussianIBLeftEigenmatrix hU hUY`. -/
@[simp, grind =] theorem gaussianIBLeftEigenmatrix_row_quadForm {covU covUY : Matrix ι ι ℝ}
    (hU : covU.PosDef) (hUY : covUY.PosDef) (i : Fin (Fintype.card ι)) :
    gaussianIBLeftEigenmatrix hU hUY i ⬝ᵥ (covU *ᵥ gaussianIBLeftEigenmatrix hU hUY i) = 1 := by
  have h1 := congrFun (congrFun (gaussianIBLeftEigenmatrix_mul_cov_mul_transpose hU hUY) i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Finset.sum_mul] at h1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [← h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hsym := congrFun (congrFun hU.isHermitian.eq r) c
  simp only [Matrix.conjTranspose_apply, star_trivial] at hsym; rw [hsym]; ring

/-- Left generalized eigenvector identity `V * (covUY * covU⁻¹) = diagonal λ * V`. -/
theorem gaussianIBLeftEigenmatrix_eigenEquation {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) :
    gaussianIBLeftEigenmatrix hU hUY * (covUY * covU⁻¹) =
      Matrix.diagonal (gaussianIBEigenvalues hU hUY) * gaussianIBLeftEigenmatrix hU hUY := by
  obtain ⟨_, _, _, _, hmul_inv, _⟩ := posDef_cfcSqrt_and_inv hU
  obtain ⟨_, hQTQ, hQMQT⟩ := gaussianIBOrthoMatrix_properties hU hUY
  set S := CFC.sqrt covU
  have hsq : S * S = covU := CFC.sqrt_mul_sqrt_self covU hU.posSemidef.nonneg
  have hSinv2 : S⁻¹ * S⁻¹ = covU⁻¹ := (Matrix.inv_eq_right_inv (by
    rw [← hsq, Matrix.mul_assoc, ← Matrix.mul_assoc S S⁻¹, hmul_inv, Matrix.one_mul,
      hmul_inv])).symm
  dsimp only [gaussianIBLeftEigenmatrix]
  calc gaussianIBOrthoMatrix hU hUY * S⁻¹ * (covUY * covU⁻¹)
      = (gaussianIBOrthoMatrix hU hUY * gaussianIBSymMatrix covU covUY *
          (gaussianIBOrthoMatrix hU hUY)ᵀ) * gaussianIBOrthoMatrix hU hUY * S⁻¹ := by
        rw [← hSinv2, gaussianIBSymMatrix_def]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (gaussianIBOrthoMatrix hU hUY)ᵀ, hQTQ, Matrix.one_mul]
    _ = Matrix.diagonal (gaussianIBEigenvalues hU hUY) *
          (gaussianIBOrthoMatrix hU hUY * S⁻¹) := by
        rw [hQMQT, Matrix.mul_assoc]

/-- Canonical Gaussian Information Bottleneck optimal projection matrix `A*`. -/
def gaussianIBOptProj {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (β : ℝ) : Matrix (Fin (Fintype.card ι)) ι ℝ :=
  Matrix.of fun i j ↦
    gaussianIBScale β (gaussianIBEigenvalues hU hUY i)
      (gaussianIBLeftEigenmatrix hU hUY i ⬝ᵥ (covU *ᵥ gaussianIBLeftEigenmatrix hU hUY i)) *
      gaussianIBLeftEigenmatrix hU hUY i j

theorem gaussianIBOptProj_def {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (β : ℝ) : gaussianIBOptProj hU hUY β = Matrix.of fun i j ↦
      gaussianIBScale β (gaussianIBEigenvalues hU hUY i)
        (gaussianIBLeftEigenmatrix hU hUY i ⬝ᵥ (covU *ᵥ gaussianIBLeftEigenmatrix hU hUY i)) *
        gaussianIBLeftEigenmatrix hU hUY i j := by
  dsimp [gaussianIBOptProj]

/-- Entrywise evaluation of `gaussianIBOptProj hU hUY β`. -/
@[simp, grind =] theorem gaussianIBOptProj_apply {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (β : ℝ) (i : Fin (Fintype.card ι)) (j : ι) :
    gaussianIBOptProj hU hUY β i j =
      gaussianIBScale β (gaussianIBEigenvalues hU hUY i) 1 *
        gaussianIBLeftEigenmatrix hU hUY i j := by
  simp [gaussianIBOptProj_def]

/-- Row characterization `gaussianIBOptProj hU hUY β i = gaussianIBScale β (λ_i) 1 • v_i`. -/
theorem gaussianIBOptProj_row {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (β : ℝ) (i : Fin (Fintype.card ι)) :
    gaussianIBOptProj hU hUY β i =
      gaussianIBScale β (gaussianIBEigenvalues hU hUY i) 1 •
        gaussianIBLeftEigenmatrix hU hUY i := by
  ext j; simp

/-- Diagonal-times-eigenmatrix factorization of `gaussianIBOptProj`. -/
theorem gaussianIBOptProj_eq_diagonal_mul {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (β : ℝ) :
    gaussianIBOptProj hU hUY β =
      Matrix.diagonal (fun i ↦ gaussianIBScale β (gaussianIBEigenvalues hU hUY i) 1) *
        gaussianIBLeftEigenmatrix hU hUY := by
  ext i j; simp [Matrix.diagonal_mul]

/-- Vanishing `gaussianIBOptProj hU hUY β = 0` for `β ≤ 1` when `(covU - covUY).PosSemidef`. -/
theorem gaussianIBOptProj_eq_zero_of_le_one {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (hdiff : (covU - covUY).PosSemidef) {β : ℝ} (hβ : β ≤ 1) :
    gaussianIBOptProj hU hUY β = 0 := by
  ext i j
  have := gaussianIBEigenvalues_pos hU hUY i; have := gaussianIBEigenvalues_le_one hU hUY hdiff i
  have hact : β * (1 - gaussianIBEigenvalues hU hUY i) ≤ 1 := by
    rcases le_or_gt β 0 with _ | _ <;> nlinarith
  simp [gaussianIBScale_of_le hact]

/-- Vanishing `gaussianIBOptProj hU hUY β = 0` for `β ≤ gaussianIBCritBeta (λ_0)`. -/
theorem gaussianIBOptProj_eq_zero_of_le_first_critBeta [Nonempty ι] {covU covUY : Matrix ι ι ℝ}
    (hU : covU.PosDef) (hUY : covUY.PosDef) (hdiff : (covU - covUY).PosDef) {β : ℝ}
    (hβ : β ≤ gaussianIBCritBeta (gaussianIBEigenvalues hU hUY ⟨0, Fintype.card_pos⟩)) :
    gaussianIBOptProj hU hUY β = 0 := by
  ext i j
  have hle := (le_gaussianIBCritBeta_iff (gaussianIBEigenvalues_lt_one hU hUY hdiff i)).mp
    (hβ.trans (monotone_gaussianIBCritBeta_eigenvalues hU hUY hdiff (Fin.zero_le i)))
  simp [gaussianIBScale_of_le hle]

/-- Mode `i` of `gaussianIBOptProj` vanishes whenever `β ≤ gaussianIBCritBeta (λ_i)`. -/
theorem gaussianIBOptProj_row_eq_zero_of_le_critBeta {covU covUY : Matrix ι ι ℝ}
    (hU : covU.PosDef)
    (hUY : covUY.PosDef) {i : Fin (Fintype.card ι)} (hlam : gaussianIBEigenvalues hU hUY i < 1)
    {β : ℝ} (hβ : β ≤ gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i)) :
    gaussianIBOptProj hU hUY β i = 0 := by
  rw [gaussianIBOptProj_row, gaussianIBScale_of_le ((le_gaussianIBCritBeta_iff hlam).mp hβ),
    zero_smul]

/-- Mode `i` of `gaussianIBOptProj` is nonzero whenever `gaussianIBCritBeta (λ_i) < β`. -/
theorem gaussianIBOptProj_row_ne_zero_of_critBeta_lt {covU covUY : Matrix ι ι ℝ}
    (hU : covU.PosDef)
    (hUY : covUY.PosDef) {i : Fin (Fintype.card ι)} (hlam : gaussianIBEigenvalues hU hUY i < 1)
    {β : ℝ} (hβ : gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) < β) :
    gaussianIBOptProj hU hUY β i ≠ 0 := by
  have hact := (gaussianIBCritBeta_lt_iff hlam).mp hβ
  have hpos : 0 < gaussianIBScale β (gaussianIBEigenvalues hU hUY i) 1 := by
    rw [gaussianIBScale_of_lt hact, mul_one]
    exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hact) (gaussianIBEigenvalues_pos hU hUY i))
  intro h0; rw [gaussianIBOptProj_row] at h0
  have hq := gaussianIBLeftEigenmatrix_row_quadForm hU hUY i
  rw [(smul_eq_zero.mp h0).resolve_left hpos.ne', Matrix.mulVec_zero, dotProduct_zero] at hq
  exact zero_ne_one hq

/-- Active-mode characterization `gaussianIBOptProj hU hUY β i = 0 ↔ β ≤ β_c(λ_i)`. -/
theorem gaussianIBOptProj_row_eq_zero_iff {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) {i : Fin (Fintype.card ι)} (hlam : gaussianIBEigenvalues hU hUY i < 1)
    (β : ℝ) : gaussianIBOptProj hU hUY β i = 0 ↔
      β ≤ gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) :=
  ⟨fun h0 ↦ not_lt.mp fun hlt ↦ gaussianIBOptProj_row_ne_zero_of_critBeta_lt hU hUY hlam hlt h0,
    gaussianIBOptProj_row_eq_zero_of_le_critBeta hU hUY hlam⟩

/-- Rank of `gaussianIBOptProj hU hUY β` equals the number of active modes `β_c(λ_i) < β`. -/
theorem rank_gaussianIBOptProj {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (hdiff : (covU - covUY).PosDef) (β : ℝ) :
    (gaussianIBOptProj hU hUY β).rank =
      Fintype.card {i : Fin (Fintype.card ι) //
        gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) < β} := by
  set D := Matrix.diagonal fun i ↦ gaussianIBScale β (gaussianIBEigenvalues hU hUY i) 1
  set V := gaussianIBLeftEigenmatrix hU hUY
  have hDV : D * V * (covU * Vᵀ) = D := by
    rw [Matrix.mul_assoc D V, ← Matrix.mul_assoc V covU,
      gaussianIBLeftEigenmatrix_mul_cov_mul_transpose hU hUY, Matrix.mul_one]
  have hrank : (D * V).rank = D.rank := le_antisymm (Matrix.rank_mul_le_left D V)
    (by simpa only [hDV] using Matrix.rank_mul_le_left (D * V) (covU * Vᵀ))
  rw [gaussianIBOptProj_eq_diagonal_mul, hrank, Matrix.rank_diagonal]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  have hlam := gaussianIBEigenvalues_lt_one hU hUY hdiff i
  refine ⟨fun hne ↦ not_le.mp fun hle ↦
      hne (gaussianIBScale_of_le ((le_gaussianIBCritBeta_iff hlam).mp hle) 1), fun hlt ↦ ?_⟩
  rw [gaussianIBScale_of_lt ((gaussianIBCritBeta_lt_iff hlam).mp hlt), mul_one]
  exact (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr ((gaussianIBCritBeta_lt_iff hlam).mp hlt))
    (gaussianIBEigenvalues_pos hU hUY i))).ne'

private lemma optProj_cov_products {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (β : ℝ) :
    let A := gaussianIBOptProj hU hUY β
    let α := fun i ↦ gaussianIBScale β (gaussianIBEigenvalues hU hUY i) 1
    A * covU * Aᵀ = Matrix.diagonal (fun i ↦ α i ^ 2) ∧
      A * covUY * Aᵀ = Matrix.diagonal (fun i ↦ gaussianIBEigenvalues hU hUY i * α i ^ 2) := by
  set α := fun i ↦ gaussianIBScale β (gaussianIBEigenvalues hU hUY i) 1
  have hA : gaussianIBOptProj hU hUY β = Matrix.diagonal α * gaussianIBLeftEigenmatrix hU hUY :=
    gaussianIBOptProj_eq_diagonal_mul hU hUY β
  change gaussianIBOptProj hU hUY β * covU * (gaussianIBOptProj hU hUY β)ᵀ = _ ∧
    gaussianIBOptProj hU hUY β * covUY * (gaussianIBOptProj hU hUY β)ᵀ = _
  refine ⟨?_, ?_⟩
  · rw [hA]; simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gaussianIBLeftEigenmatrix hU hUY),
      ← Matrix.mul_assoc (gaussianIBLeftEigenmatrix hU hUY * covU),
      gaussianIBLeftEigenmatrix_mul_cov_mul_transpose hU hUY, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  · rw [hA]; simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gaussianIBLeftEigenmatrix hU hUY),
      ← Matrix.mul_assoc (gaussianIBLeftEigenmatrix hU hUY * covUY),
      gaussianIBLeftEigenmatrix_mul_condCov_mul_transpose hU hUY, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring

private lemma optProj_act_identities {β lam : ℝ} (hlam : 0 < lam) (hact : 1 < β * (1 - lam)) :
    let α := gaussianIBScale β lam 1
    1 + α ^ 2 = (β - 1) * (1 - lam) / lam ∧ 1 + lam * α ^ 2 = β * (1 - lam) := by
  have hsq : gaussianIBScale β lam 1 ^ 2 = (β * (1 - lam) - 1) / lam := by
    simpa using gaussianIBScale_sq hlam zero_lt_one hact
  exact ⟨by rw [hsq]; field_simp [hlam.ne']; ring, by rw [hsq]; field_simp [hlam.ne']; ring⟩

/-- First-order stationarity of `gaussianIBOptProj` for every `β : ℝ`. -/
theorem fderiv_gaussianIBObjective_optProj_eq_zero {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (β : ℝ) :
    fderiv ℝ (gaussianIBObjective covU covUY β) (gaussianIBOptProj hU hUY β) = 0 := by
  rw [fderiv_gaussianIBObjective_eq_zero_iff hU.posSemidef hUY.posSemidef]
  obtain ⟨hAU, hAUY⟩ := optProj_cov_products hU hUY β; dsimp only at hAU hAUY
  set α := fun i ↦ gaussianIBScale β (gaussianIBEigenvalues hU hUY i) 1
  set lam := gaussianIBEigenvalues hU hUY; set V := gaussianIBLeftEigenmatrix hU hUY
  have hMU : (gaussianIBOptProj hU hUY β * covU * (gaussianIBOptProj hU hUY β)ᵀ + 1)⁻¹ =
      Matrix.diagonal (fun i ↦ (1 + α i ^ 2)⁻¹) := Matrix.inv_eq_right_inv (by
    rw [hAU, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal]
    dsimp only [α]
    rw [show (fun i ↦ (gaussianIBScale β (lam i) 1 ^ 2 + 1) *
        (1 + gaussianIBScale β (lam i) 1 ^ 2)⁻¹) = fun _ ↦ 1 from funext fun i ↦ by
      rw [add_comm (gaussianIBScale β (lam i) 1 ^ 2) 1,
        mul_inv_cancel₀ (by linarith [sq_nonneg (gaussianIBScale β (lam i) 1)])],
      Matrix.diagonal_one])
  have hMUY : (gaussianIBOptProj hU hUY β * covUY * (gaussianIBOptProj hU hUY β)ᵀ + 1)⁻¹ =
      Matrix.diagonal (fun i ↦ (1 + lam i * α i ^ 2)⁻¹) := Matrix.inv_eq_right_inv (by
    rw [hAUY, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal]
    dsimp only [α]
    rw [show (fun i ↦ (lam i * gaussianIBScale β (lam i) 1 ^ 2 + 1) *
        (1 + lam i * gaussianIBScale β (lam i) 1 ^ 2)⁻¹) = fun _ ↦ 1 from funext fun i ↦ by
      have hl := (gaussianIBEigenvalues_pos hU hUY i).le
      rw [add_comm (lam i * gaussianIBScale β (lam i) 1 ^ 2) 1,
        mul_inv_cancel₀ (by nlinarith [sq_nonneg (gaussianIBScale β (lam i) 1)])],
      Matrix.diagonal_one])
  have hVUY : V * covUY = Matrix.diagonal lam * (V * covU) := by
    calc V * covUY = (V * (covUY * covU⁻¹)) * covU := by
          simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul covU
            (isUnit_iff_ne_zero.mpr hU.det_pos.ne'), Matrix.mul_one]
      _ = Matrix.diagonal lam * (V * covU) := by
          rw [gaussianIBLeftEigenmatrix_eigenEquation hU hUY, Matrix.mul_assoc]
  have hA : gaussianIBOptProj hU hUY β = Matrix.diagonal α * V :=
    gaussianIBOptProj_eq_diagonal_mul hU hUY β
  rw [show (gaussianIBOptProj hU hUY β * covU * (gaussianIBOptProj hU hUY β)ᵀ + 1)⁻¹ *
      gaussianIBOptProj hU hUY β * covU =
      Matrix.diagonal (fun i ↦ α i / (1 + α i ^ 2)) * (V * covU) by
        rw [hMU, hA, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]
        congr 2; ext i; exact inv_mul_eq_div _ _,
    show (gaussianIBOptProj hU hUY β * covUY * (gaussianIBOptProj hU hUY β)ᵀ + 1)⁻¹ *
      gaussianIBOptProj hU hUY β * covUY =
      Matrix.diagonal (fun i ↦ lam i * α i / (1 + lam i * α i ^ 2)) * (V * covU) by
        rw [hMUY, hA, Matrix.mul_assoc, Matrix.mul_assoc, hVUY, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 2; ext i; rw [inv_mul_eq_div]; ring,
    ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
    ← Matrix.add_mul, Matrix.diagonal_add]
  simp only [Pi.smul_apply]
  rw [show Matrix.diagonal (fun i ↦ (1 - β) • (α i / (1 + α i ^ 2)) +
      β • (lam i * α i / (1 + lam i * α i ^ 2))) = 0 by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, smul_eq_mul]
        have hl := gaussianIBEigenvalues_pos hU hUY i
        by_cases hact : 1 < β * (1 - lam i)
        · obtain ⟨h1, h2⟩ := optProj_act_identities hl hact
          have h1ne : 1 + α i ^ 2 ≠ 0 := by linarith [sq_nonneg (α i)]
          have h2ne : 1 + lam i * α i ^ 2 ≠ 0 := by nlinarith [sq_nonneg (α i)]
          have hlne : lam i ≠ 0 := hl.ne'
          have hfrac : (1 - β) * (α i / (1 + α i ^ 2)) +
              β * (lam i * α i / (1 + lam i * α i ^ 2)) =
              α i * ((1 - β) * (1 + lam i * α i ^ 2) + β * lam i * (1 + α i ^ 2)) /
                ((1 + α i ^ 2) * (1 + lam i * α i ^ 2)) := by
            rw [show (1 - β) * (α i / (1 + α i ^ 2)) =
                  (1 - β) * α i / (1 + α i ^ 2) by ring,
              show β * (lam i * α i / (1 + lam i * α i ^ 2)) =
                  β * lam i * α i / (1 + lam i * α i ^ 2) by ring,
              div_add_div _ _ h1ne h2ne]; ring
          rw [hfrac, h1, h2, show (1 - β) * (β * (1 - lam i)) +
              β * lam i * ((β - 1) * (1 - lam i) / lam i) = 0 by
                field_simp [hlne]; ring,
            mul_zero, zero_div]
        · rw [show α i = 0 from gaussianIBScale_of_le (not_lt.mp hact) 1]; simp
      · simp [hij], Matrix.zero_mul]

/-- Generalized eigenvector equation at `gaussianIBOptProj` for `β ≠ 0`. -/
theorem gaussianIBOptProj_eigenEquation {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) {β : ℝ} (hβ : β ≠ 0) :
    let A := gaussianIBOptProj hU hUY β
    ((β - 1) / β) • ((A * covUY * Aᵀ + 1) * (A * covU * Aᵀ + 1)⁻¹ * A) =
      A * (covUY * covU⁻¹) := by
  dsimp only; have h := fderiv_gaussianIBObjective_optProj_eq_zero hU hUY β
  rwa [fderiv_gaussianIBObjective_eq_zero_iff hU.posSemidef hUY.posSemidef,
    gaussianIB_stationarity_iff_eigenEquation hU hUY.posSemidef hβ] at h

/-! ### 2. Fiedler's Determinant Inequality and Global Variational Optimality -/

private def eigFin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (i : Fin n) : ℝ :=
  hM.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)

private def projMat (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.val < k then 1 else 0

private lemma diagonal_isHermitian_real {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]

private lemma projMat_posSemidef (n k : ℕ) : (projMat n k).PosSemidef := by
  rw [projMat, Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> norm_num

private lemma one_sub_projMat_posSemidef (n k : ℕ) : (1 - projMat n k).PosSemidef := by
  rw [show (1 : Matrix (Fin n) (Fin n) ℝ) - projMat n k =
    Matrix.diagonal fun i : Fin n ↦ if i.val < k then 0 else 1 by
      rw [projMat, ← Matrix.diagonal_one, Matrix.diagonal_sub]
      congr 1; ext i; split_ifs <;> ring,
    Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> norm_num

private lemma trace_projMat {n k : ℕ} (hk : k ≤ n) : (projMat n k).trace = (k : ℝ) := by
  rw [projMat, Matrix.trace_diagonal, Finset.sum_boole, show
    Finset.univ.filter (fun i : Fin n ↦ i.val < k) = Finset.univ.map
      ⟨fun j : Fin k ↦ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩,
    Finset.card_map, Finset.card_fin]

private lemma eigFin_le_add_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.PosSemidef) (hAB : (A + B).IsHermitian) (i : Fin n) :
    eigFin hA i ≤ eigFin hAB i := by
  have hn : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact Nat.zero_lt_of_lt i.isLt
  have h1 := hA.le_eigenvaluesInc_add hB.isHermitian hAB
    (Fin.cast (Fintype.card_fin n).symm i) ⟨0, hn⟩ (Nat.zero_le _)
  have h0 := hB.eigenvaluesInc_nonneg ⟨0, hn⟩
  have hidx : (⟨(Fin.cast (Fintype.card_fin n).symm i).val - 0, by omega⟩ :
      Fin (Fintype.card (Fin n))) = Fin.cast (Fintype.card_fin n).symm i :=
    Fin.ext (Nat.sub_zero _)
  rw [hidx] at h1; dsimp only [eigFin]; linarith

private lemma det_eq_prod_eigFin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    M.det = ∏ i : Fin n, eigFin hM i := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) := (finCongr (Fintype.card_fin n)).symm
  let r : Fin n ≃ Fin n := Equiv.ofBijective Fin.rev Fin.rev_bijective
  rw [hM.det_eq_prod_eigenvalues, ← e.prod_comp]
  simp_rw [e, hM.eigenvalues_apply_equivOfCardEq]
  rw [← (r.trans c).prod_comp]
  exact Finset.prod_congr rfl fun i _ ↦ by
    dsimp only [eigFin, r, c, Equiv.trans_apply, Equiv.ofBijective_apply]
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    congr 2; ext; simp [Fin.val_rev]

private lemma sum_eigFin_eq_trace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    ∑ i : Fin n, eigFin hM i = M.trace := by
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) := (finCongr (Fintype.card_fin n)).symm
  have htr : ∑ j : Fin (Fintype.card (Fin n)), hM.eigenvaluesInc j = M.trace := by
    simpa using hM.sum_eigenvaluesInc_eq_re_trace
  rw [← htr, ← c.sum_comp]; rfl

private lemma majorizedBy_eigenvaluesInc_add_projMat {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.MajorizedBy
      (eigFin (hM.add ((diagonal_isHermitian_real
        fun i : Fin n ↦ if i.val < k then 1 else 0).smul_real c)))
      (fun i ↦ if n - k ≤ i.val then eigFin hM i + c else eigFin hM i) := by
  let hM' : (M + c • projMat n k).IsHermitian :=
    hM.add ((diagonal_isHermitian_real fun i : Fin n ↦ if i.val < k then 1 else 0).smul_real c)
  change TauCeti.MajorizedBy (eigFin hM') _
  set v : Fin n → ℝ := fun i ↦ if n - k ≤ i.val then eigFin hM i + c else eigFin hM i
  have hm_eig : Monotone (eigFin hM) := fun _ _ h ↦
    hM.eigenvaluesInc_mono (by simpa only [Fin.le_def, Fin.val_cast] using h)
  have hm_eig' : Monotone (eigFin hM') := fun _ _ h ↦
    hM'.eigenvaluesInc_mono (by simpa only [Fin.le_def, Fin.val_cast] using h)
  have hv_m : Monotone v := fun _ _ h ↦ by
    dsimp only [v]; split_ifs <;> first | omega | linarith [hm_eig h]
  have hlo : ∀ i : Fin n, eigFin hM i ≤ eigFin hM' i :=
    eigFin_le_add_posSemidef hM ((projMat_posSemidef n k).smul hc) hM'
  have hhi : ∀ i : Fin n, eigFin hM' i ≤ eigFin hM i + c := fun i ↦ by
    have hrem := (one_sub_projMat_posSemidef n k).smul hc
    have hAff := hM.smul_one_add_smul_real c 1; have hsum := hM'.add hrem.isHermitian
    have h1 := eigFin_le_add_posSemidef hM' hrem hsum i
    have heq : eigFin hsum i = c + eigFin hM i := by
      dsimp only [eigFin]
      rw [congrFun (hsum.eigenvaluesInc_congr (by simp only [smul_sub, one_smul]; abel :
          M + c • projMat n k + c • (1 - projMat n k) =
            c • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : ℝ) • M) hAff) _,
        hM.eigenvaluesInc_smul_one_add_real_of_nonneg c zero_le_one hAff _, one_mul]
    linarith
  have hsum_eq : ∑ i : Fin n, eigFin hM' i = ∑ i : Fin n, v i := by
    have hsplit : ∑ i : Fin n, v i =
        (∑ i : Fin n, eigFin hM i) + ∑ i : Fin n, if (Fin.rev i).val < k then c else 0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [v]; simp only [Fin.val_rev]; split_ifs <;> first | omega | ring
    have htrp := congrArg (fun x : ℝ ↦ c * x) (trace_projMat hk)
    simp only [projMat, Matrix.trace_diagonal, Finset.mul_sum, mul_ite, mul_one, mul_zero] at htrp
    have hrev : (∑ i : Fin n, if (Fin.rev i).val < k then c else 0) =
        ∑ i : Fin n, if i.val < k then c else 0 :=
      Equiv.sum_comp (Equiv.ofBijective Fin.rev Fin.rev_bijective)
        (fun i : Fin n ↦ if i.val < k then c else 0)
    rw [sum_eigFin_eq_trace hM', Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      trace_projMat hk, ← sum_eigFin_eq_trace hM, hsplit, hrev, htrp]
  rw [TauCeti.majorizedBy_iff]; refine ⟨fun m ↦ ?_, hsum_eq⟩
  rw [TauCeti.incSort_eq_self_of_monotone hv_m, TauCeti.incSort_eq_self_of_monotone hm_eig',
    ← TauCeti.prefixSum_min m v, ← TauCeti.prefixSum_min m (eigFin hM')]
  set m' := min m n; by_cases hcase : m' ≤ n - k
  · simp only [TauCeti.prefixSum_def]
    exact Finset.sum_le_sum fun i hi ↦ by
      have : i.val < m' := (Finset.mem_filter.mp hi).2
      have hnot : ¬ n - k ≤ i.val := by omega
      simp only [v, hnot, ↓reduceIte]; exact hlo i
  · have htail : (∑ i : Fin n with ¬ i.val < m', eigFin hM' i) ≤
        ∑ i : Fin n with ¬ i.val < m', v i := Finset.sum_le_sum fun i hi ↦ by
      have : ¬ i.val < m' := (Finset.mem_filter.mp hi).2
      have hyes : n - k ≤ i.val := by omega
      simp only [v, hyes, ↓reduceIte]; exact hhi i
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < m')
      (eigFin hM')
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < m') v
    simp only [TauCeti.prefixSum_def]; linarith

private def clampedTail {n : ℕ} (d : Fin n → ℝ) (m : ℕ) (hm : m < n) : Fin n → ℝ :=
  fun j ↦ if j.val < m then d ⟨m, hm⟩ else d j

private lemma antitone_clampedTail {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d)
    (m : ℕ) (hm : m < n) :
    Antitone (clampedTail d m hm) := fun a b hab ↦ by
  dsimp only [clampedTail]
  by_cases ha : a.val < m <;> by_cases hb : b.val < m <;> simp only [ha, hb, ↓reduceIte]
  · exact le_rfl
  · have hbm : m ≤ b.val := by omega
    exact hd (Fin.le_def.mpr hbm)
  · have : a.val ≤ b.val := hab; omega
  · exact hd hab

private lemma majorizedBy_add_step_tail {n : ℕ} {a b : Fin n → ℝ} (hab : TauCeti.MajorizedBy a b)
    (ha : Monotone a) (hb : Monotone b) {k : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    let step : Fin n → ℝ := fun i ↦ if n - k ≤ i.val then c else 0
    TauCeti.MajorizedBy (fun i ↦ a i + step i) (fun i ↦ b i + step i) := by
  intro step
  have hsm : Monotone step := fun _ _ h ↦ by
    dsimp only [step]; split_ifs <;> first | omega | linarith
  rw [TauCeti.majorizedBy_iff] at hab ⊢
  refine ⟨fun l ↦ ?_, by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hab.2]⟩
  have hl := hab.1 l
  rw [TauCeti.incSort_eq_self_of_monotone hb, TauCeti.incSort_eq_self_of_monotone ha] at hl
  rw [TauCeti.incSort_eq_self_of_monotone (hb.add hsm),
    TauCeti.incSort_eq_self_of_monotone (ha.add hsm)]
  simp only [TauCeti.prefixSum_def] at hl ⊢; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

private lemma majorizedBy_eigenvaluesInc_diagonal_add {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsHermitian) :
    TauCeti.MajorizedBy (eigFin ((diagonal_isHermitian_real d).add hY))
      (fun i ↦ eigFin hY i + d i.rev) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [TauCeti.majorizedBy_iff]; exact ⟨fun _ ↦ by simp [TauCeti.prefixSum_def], by simp⟩
  · have hind : ∀ k : ℕ, (hk : k < n) →
        let m := n - 1 - k; have hm : m < n := by omega
        TauCeti.MajorizedBy (eigFin ((diagonal_isHermitian_real (clampedTail d m hm)).add hY))
          (fun i ↦ eigFin hY i + clampedTail d m hm i.rev) := by
      intro k; induction k with
      | zero =>
        intro _; dsimp only; set m := n - 1; have hm : m < n := Nat.sub_lt hn zero_lt_one
        have hf : clampedTail d m hm = fun _ ↦ d ⟨m, hm⟩ := funext fun j ↦ by
          dsimp only [clampedTail]
          by_cases hj : j.val < m
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj,
              show j = ⟨m, hm⟩ from
                Fin.ext (by change j.val = m; have := j.isLt; dsimp only [m] at hj ⊢; omega)]
        have hmat : Matrix.diagonal (clampedTail d m hm) + Y =
            d ⟨m, hm⟩ • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : ℝ) • Y := by
          rw [hf, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, one_smul]
          congr 1; ext i j; simp [Matrix.diagonal_apply]
        have hAff := hY.smul_one_add_smul_real (d ⟨m, hm⟩) 1
        let hMk : (Matrix.diagonal (clampedTail d m hm) + Y).IsHermitian :=
          (diagonal_isHermitian_real (clampedTail d m hm)).add hY
        rw [show eigFin hMk = fun i : Fin n ↦ eigFin hY i + clampedTail d m hm i.rev from
          funext fun i ↦ by
            dsimp only [eigFin]
            rw [congrFun (hMk.eigenvaluesInc_congr hmat hAff) _,
              hY.eigenvaluesInc_smul_one_add_real_of_nonneg (d ⟨m, hm⟩) zero_le_one hAff _,
              one_mul, hf, add_comm]]
        exact TauCeti.MajorizedBy.refl _
      | succ k ih =>
        intro hk; dsimp only; set m := n - 1 - (k + 1); have hm : m < n := by omega
        set m' := n - 1 - k; have hm' : m' < n := by omega
        have hm'_eq : m' = m + 1 := by dsimp only [m, m']; omega
        set f := clampedTail d m hm; set f' := clampedTail d m' hm'
        let hMk : (Matrix.diagonal f + Y).IsHermitian := (diagonal_isHermitian_real f).add hY
        let hMk' : (Matrix.diagonal f' + Y).IsHermitian := (diagonal_isHermitian_real f').add hY
        set c := d ⟨m, hm⟩ - d ⟨m', hm'⟩
        have hc : 0 ≤ c :=
          sub_nonneg.mpr (hd (Fin.le_def.mpr (by change m ≤ m'; dsimp only [m, m']; omega)))
        have hdiag_step : Matrix.diagonal f = Matrix.diagonal f' + c • projMat n (m + 1) := by
          rw [projMat, ← Matrix.diagonal_smul, Matrix.diagonal_add]; congr 1; ext j
          simp only [Pi.smul_apply, smul_eq_mul, f, f', clampedTail, c]
          change clampedTail d m hm j =
            clampedTail d m' hm' j + c * (if j.val < m + 1 then 1 else 0)
          dsimp only [clampedTail, c]
          by_cases h1 : j.val < m
          · have h2 : j.val < m' := by omega
            have h3 : j.val < m + 1 := by omega
            simp only [h1, h2, h3, ↓reduceIte]; ring
          · by_cases h2 : j.val < m + 1
            · have h3 : j.val < m' := by omega
              have hj_eq : j = ⟨m, hm⟩ := Fin.ext (by change j.val = m; omega)
              simp only [h1, h2, h3, ↓reduceIte]; rw [hj_eq]; ring
            · have h3 : ¬ j.val < m' := by omega
              simp only [h1, h2, h3, ↓reduceIte]; ring
        have hstep :
            Matrix.diagonal f + Y = (Matrix.diagonal f' + Y) + c • projMat n (m + 1) := by
          rw [hdiag_step]; abel
        let hsh : ((Matrix.diagonal f' + Y) + c • projMat n (m + 1)).IsHermitian :=
          hMk'.add ((diagonal_isHermitian_real _).smul_real c)
        have hmaj1 : TauCeti.MajorizedBy (eigFin hMk)
            (fun i ↦ eigFin hMk' i + if n - (m + 1) ≤ i.val then c else 0) := by
          rw [show eigFin hMk = eigFin hsh from
              funext fun i ↦ congrFun (hMk.eigenvaluesInc_congr hstep hsh) _,
            show (fun i : Fin n ↦ eigFin hMk' i + if n - (m + 1) ≤ i.val then c else 0) =
              fun i ↦ if n - (m + 1) ≤ i.val then eigFin hMk' i + c else eigFin hMk' i from
              funext fun _ ↦ by split_ifs <;> ring]
          exact majorizedBy_eigenvaluesInc_add_projMat hMk' (by omega : m + 1 ≤ n) hc
        have hmaj2 := majorizedBy_add_step_tail (ih (by omega))
          (fun _ _ h ↦ hMk'.eigenvaluesInc_mono
            (by simpa only [Fin.le_def, Fin.val_cast] using h))
          (fun _ _ h ↦ add_le_add
            (hY.eigenvaluesInc_mono (by simpa only [Fin.le_def, Fin.val_cast] using h))
            (antitone_clampedTail hd m' hm' (Fin.rev_le_rev.mpr h))) (k := m + 1) hc
        dsimp only at hmaj2
        have hcomb : (fun i : Fin n ↦
            eigFin hY i + clampedTail d m' hm' i.rev + if n - (m + 1) ≤ i.val then c else 0) =
            fun i ↦ eigFin hY i + clampedTail d m hm i.rev := funext fun i ↦ by
          dsimp only [clampedTail, c]
          by_cases h1 : (i.rev).val < m
          · have h2 : (i.rev).val < m' := by omega
            have h3 : n - (m + 1) ≤ i.val := by simp only [Fin.val_rev] at h1; omega
            simp only [h1, h2, h3, ↓reduceIte]; ring
          · by_cases h3 : n - (m + 1) ≤ i.val
            · have h2 : (i.rev).val < m' := by simp only [Fin.val_rev]; omega
              have hrev_eq : i.rev = ⟨m, hm⟩ := Fin.ext (by
                change (i.rev).val = m; simp only [Fin.val_rev] at h1 ⊢; omega)
              simp only [h1, h2, h3, ↓reduceIte]; rw [hrev_eq]; ring
            · have h2 : ¬ (i.rev).val < m' := by simp only [Fin.val_rev]; omega
              simp only [h1, h2, h3, ↓reduceIte]; ring
        rw [hcomb] at hmaj2
        exact hmaj1.trans hmaj2
    have hlast := hind (n - 1) (Nat.sub_lt hn zero_lt_one); dsimp only at hlast
    have hfe : clampedTail d (n - 1 - (n - 1)) (by omega) = d := funext fun j ↦ by
      dsimp only [clampedTail]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    let hMk_e : (Matrix.diagonal (clampedTail d (n - 1 - (n - 1)) (by omega)) + Y).IsHermitian :=
      (diagonal_isHermitian_real (clampedTail d (n - 1 - (n - 1)) (by omega))).add hY
    rwa [show eigFin hMk_e = eigFin ((diagonal_isHermitian_real d).add hY) from
      funext fun i ↦ congrFun (hMk_e.eigenvaluesInc_congr (by rw [hfe])
        ((diagonal_isHermitian_real d).add hY)) _, hfe] at hlast

private lemma sum_log_diag_add_eigenvaluesInc_le_log_det {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d)
    (hd_pos : ∀ i, 0 < d i) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosSemidef) :
    ∑ i : Fin n, Real.log (d i.rev + eigFin hY.isHermitian i) ≤
      Real.log (Matrix.diagonal d + Y).det := by
  have hM_pd := (Matrix.posDef_diagonal_iff.mpr hd_pos).add_posSemidef hY
  have hkar := TauCeti.MajorizedBy.sum_comp_ge_of_concaveOn
    (majorizedBy_eigenvaluesInc_diagonal_add hd hY.isHermitian)
    strictConcaveOn_log_Ioi.concaveOn fun i ↦ Set.mem_Ioi.mpr
      (add_pos_of_nonneg_of_pos (hY.eigenvaluesInc_nonneg _) (hd_pos i.rev))
  have hpos_eig : ∀ i : Fin n, 0 < eigFin hM_pd.isHermitian i := fun i ↦ by
    dsimp only [eigFin]; rw [Matrix.IsHermitian.eigenvaluesInc_def,
      ← hM_pd.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hM_pd.eigenvalues_pos _
  have hM_eq : eigFin ((diagonal_isHermitian_real d).add hY.isHermitian) =
      eigFin hM_pd.isHermitian := rfl
  rw [hM_eq] at hkar
  rw [det_eq_prod_eigFin hM_pd.isHermitian, Real.log_prod fun i _ ↦ (hpos_eig i).ne']
  simpa only [Function.comp_apply, add_comm] using hkar

private lemma hasDerivAt_gibScalar (β lam : ℝ) {t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ ↦ (1 - β) * Real.log (1 + s) + β * Real.log (1 + lam * s))
      ((lam * t - (β * (1 - lam) - 1)) / ((1 + t) * (1 + lam * t))) t := by
  have ht1 : 1 + t ≠ 0 := by linarith
  have ht2 : 1 + lam * t ≠ 0 := by nlinarith
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - β) * Real.log (1 + s)) ((1 - β) * (1 + t)⁻¹) t := by
    simpa only [id_eq, one_div] using
      (((hasDerivAt_id t).const_add (1 : ℝ)).log ht1).const_mul (1 - β)
  have h2 : HasDerivAt (fun s : ℝ ↦ β * Real.log (1 + lam * s))
      (β * (lam * (1 + lam * t)⁻¹)) t := by
    have hm : HasDerivAt (fun s : ℝ ↦ 1 + lam * s) lam t := by
      simpa using ((hasDerivAt_id t).const_mul lam).const_add (1 : ℝ)
    simpa only [div_eq_mul_inv] using (hm.log ht2).const_mul β
  exact (h1.add h2).congr_deriv (by field_simp [ht1, ht2]; ring)

private lemma continuousOn_gibScalar (β lam : ℝ) (hlam : 0 < lam) :
    ContinuousOn (fun s : ℝ ↦ (1 - β) * Real.log (1 + s) + β * Real.log (1 + lam * s))
      (Set.Ici (0 : ℝ)) :=
  (continuousOn_const.mul (Real.continuousOn_log.comp (by fun_prop) fun _ ht ↦
    ne_of_gt (by linarith [Set.mem_Ici.mp ht]))).add
    (continuousOn_const.mul (Real.continuousOn_log.comp (by fun_prop) fun _ ht ↦
      ne_of_gt (by nlinarith [Set.mem_Ici.mp ht])))

private lemma gib_scalar_min_le (β : ℝ) {lam : ℝ} (hlam : 0 < lam) {u : ℝ} (hu : 0 ≤ u) :
    let uStar : ℝ := if 1 < β * (1 - lam) then (β * (1 - lam) - 1) / lam else 0
    (1 - β) * Real.log (1 + uStar) + β * Real.log (1 + lam * uStar) ≤
      (1 - β) * Real.log (1 + u) + β * Real.log (1 + lam * u) := by
  intro uStar; have hcont := continuousOn_gibScalar β lam hlam
  by_cases hact : 1 < β * (1 - lam)
  · have huS : uStar = (β * (1 - lam) - 1) / lam := ite_eq_left_iff.mpr fun h ↦ absurd hact h
    have huSp : 0 < uStar := huS ▸ div_pos (sub_pos.mpr hact) hlam
    rcases le_total u uStar with hle | hge
    · refine (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) uStar)
        (hcont.mono Set.Icc_subset_Ici_self)
        (fun t ht ↦ (hasDerivAt_gibScalar β lam hlam
          (by rw [interior_Icc] at ht; exact ht.1.le)).hasDerivWithinAt)
        fun t ht ↦ ?_) ⟨hu, hle⟩ ⟨huSp.le, le_rfl⟩ hle
      rw [interior_Icc] at ht
      have hm := mul_le_mul_of_nonneg_left ht.2.le hlam.le
      rw [huS, mul_div_cancel₀ _ hlam.ne'] at hm
      exact div_nonpos_of_nonpos_of_nonneg (by linarith)
        (mul_pos (by linarith [ht.1]) (by nlinarith [ht.1])).le
    · refine (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici uStar)
        (hcont.mono (Set.Ici_subset_Ici.mpr huSp.le))
        (fun t ht ↦ (hasDerivAt_gibScalar β lam hlam
          (by rw [interior_Ici] at ht; exact huSp.le.trans ht.le)).hasDerivWithinAt)
        fun t ht ↦ ?_) le_rfl hge hge
      rw [interior_Ici] at ht
      have hm := mul_le_mul_of_nonneg_left ht.le hlam.le
      rw [huS, mul_div_cancel₀ _ hlam.ne'] at hm; have := huSp.trans ht
      exact div_nonneg (by linarith) (mul_pos (by linarith) (by nlinarith)).le
  · rw [show uStar = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hact]
    refine (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ)) hcont
      (fun t ht ↦ (hasDerivAt_gibScalar β lam hlam
        (by rw [interior_Ici] at ht; exact ht.le)).hasDerivWithinAt)
      fun t ht ↦ ?_) le_rfl hu hu
    rw [interior_Ici] at ht
    have ht0 : 0 < t := ht
    have := mul_pos hlam ht0
    exact div_nonneg (by linarith [not_lt.mp hact]) (mul_pos (by linarith) (by nlinarith)).le

private lemma optProj_log_det_formulas {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (β : ℝ) :
    let A := gaussianIBOptProj hU hUY β; let lam := gaussianIBEigenvalues hU hUY
    let uStar := fun j ↦ if 1 < β * (1 - lam j) then (β * (1 - lam j) - 1) / lam j else 0
    Real.log (A * covU * Aᵀ + 1).det = ∑ j : Fin (Fintype.card ι), Real.log (1 + uStar j) ∧
      Real.log (A * covUY * Aᵀ + 1).det =
        ∑ j : Fin (Fintype.card ι), Real.log (1 + lam j * uStar j) := by
  dsimp only; obtain ⟨hAU, hAUY⟩ := optProj_cov_products hU hUY β; dsimp only at hAU hAUY
  set lam := gaussianIBEigenvalues hU hUY; set α := fun j ↦ gaussianIBScale β (lam j) 1
  have hu : ∀ j, (if 1 < β * (1 - lam j) then (β * (1 - lam j) - 1) / lam j else 0) =
      α j ^ 2 := fun j ↦ by
    dsimp only [α]; by_cases hact : 1 < β * (1 - lam j)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hact h]
      have hsq := gaussianIBScale_sq (gaussianIBEigenvalues_pos hU hUY j) zero_lt_one hact
      rw [mul_one] at hsq
      exact hsq.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hact,
        gaussianIBScale_of_le (not_lt.mp hact) 1, sq, zero_mul]
  simp_rw [hu]
  exact ⟨by rw [hAU, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal,
              Real.log_prod fun j _ ↦ by linarith [sq_nonneg (α j)]]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm],
    by rw [hAUY, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal,
         Real.log_prod fun j _ ↦ by
           nlinarith [gaussianIBEigenvalues_pos hU hUY j, sq_nonneg (α j)]]
       exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]⟩

private lemma gaussianIBObjective_optProj_eq_sum {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (β : ℝ) :
    let lam := gaussianIBEigenvalues hU hUY
    let uStar := fun j ↦ if 1 < β * (1 - lam j) then (β * (1 - lam j) - 1) / lam j else 0
    gaussianIBObjective covU covUY β (gaussianIBOptProj hU hUY β) =
      2⁻¹ * ∑ j : Fin (Fintype.card ι),
        ((1 - β) * Real.log (1 + uStar j) + β * Real.log (1 + lam j * uStar j)) := by
  dsimp only; obtain ⟨hU', hUY'⟩ := optProj_log_det_formulas hU hUY β; dsimp only at hU' hUY'
  rw [gaussianIBObjective_eq_log_det, hU', hUY', Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

private lemma sylvester_whitened_dets {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℝ) :
    let B : Matrix κ (Fin (Fintype.card ι)) ℝ :=
      A * CFC.sqrt covU * (gaussianIBOrthoMatrix hU hUY)ᵀ
    let Y := Bᵀ * B
    (A * covU * Aᵀ + 1).det = (1 + Y).det ∧
      (A * covUY * Aᵀ + 1).det =
        (1 + Y * Matrix.diagonal (gaussianIBEigenvalues hU hUY)).det := by
  dsimp only; obtain ⟨_, hQTQ, hQMQT⟩ := gaussianIBOrthoMatrix_properties hU hUY
  obtain ⟨_, _, hStr, _, hmul_inv, hinv_mul⟩ := posDef_cfcSqrt_and_inv hU
  set Q := gaussianIBOrthoMatrix hU hUY; set S := CFC.sqrt covU
  set lam := gaussianIBEigenvalues hU hUY
  set B : Matrix κ (Fin (Fintype.card ι)) ℝ := A * S * Qᵀ
  have hsq : S * S = covU := CFC.sqrt_mul_sqrt_self covU hU.posSemidef.nonneg
  have hSM : S * gaussianIBSymMatrix covU covUY * S = covUY := by
    rw [gaussianIBSymMatrix_def]; dsimp only [S]
    calc CFC.sqrt covU * ((CFC.sqrt covU)⁻¹ * covUY * (CFC.sqrt covU)⁻¹) * CFC.sqrt covU
        = (CFC.sqrt covU * (CFC.sqrt covU)⁻¹) * covUY *
            ((CFC.sqrt covU)⁻¹ * CFC.sqrt covU) := by simp only [Matrix.mul_assoc]
      _ = covUY := by rw [hmul_inv, hinv_mul, Matrix.one_mul, Matrix.mul_one]
  have hcovUY : covUY = S * Qᵀ * Matrix.diagonal lam * Q * S := by
    calc covUY = S * ((Qᵀ * Q) * gaussianIBSymMatrix covU covUY * (Qᵀ * Q)) * S := by
          rw [hQTQ, Matrix.one_mul, Matrix.mul_one, hSM]
      _ = S * Qᵀ * (Q * gaussianIBSymMatrix covU covUY * Qᵀ) * Q * S := by
          simp only [Matrix.mul_assoc]
      _ = S * Qᵀ * Matrix.diagonal lam * Q * S := by rw [hQMQT]
  have hBT : Bᵀ = Q * S * Aᵀ := by
    dsimp only [B]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hStr, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [show A * covU * Aᵀ = B * Bᵀ by
        rw [← hsq, hBT]; dsimp only [B]
        calc A * (S * S) * Aᵀ = A * S * (Qᵀ * Q) * S * Aᵀ := by
              rw [hQTQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = A * S * Qᵀ * (Q * S * Aᵀ) := by simp only [Matrix.mul_assoc],
      add_comm, Matrix.det_one_add_mul_comm B Bᵀ]
  · rw [show A * covUY * Aᵀ = (B * Matrix.diagonal lam) * Bᵀ by
        rw [hcovUY, hBT]; dsimp only [B]; simp only [Matrix.mul_assoc],
      add_comm, Matrix.det_one_add_mul_comm (B * Matrix.diagonal lam) Bᵀ, ← Matrix.mul_assoc]

private lemma log_det_one_add_posSemidef {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosSemidef) :
    Real.log (1 + Y).det = ∑ i : Fin n, Real.log (1 + eigFin hY.isHermitian i) := by
  have hAff := hY.isHermitian.smul_one_add_smul_real 1 1
  have h1Y : (1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : ℝ) • Y = 1 + Y := by simp
  have h1Y_pd := Matrix.PosDef.one.add_posSemidef hY
  have heig : ∀ i : Fin n, eigFin h1Y_pd.isHermitian i = 1 + eigFin hY.isHermitian i := fun i ↦ by
    dsimp only [eigFin]
    rw [congrFun (h1Y_pd.isHermitian.eigenvaluesInc_congr h1Y.symm hAff) _,
      hY.isHermitian.eigenvaluesInc_smul_one_add_real_of_nonneg 1 zero_le_one hAff _, one_mul]
  rw [det_eq_prod_eigFin h1Y_pd.isHermitian, Finset.prod_congr rfl fun i _ ↦ heig i,
    Real.log_prod fun i _ ↦ by
      have := hY.eigenvaluesInc_nonneg (Fin.cast (Fintype.card_fin n).symm i)
      dsimp only [eigFin]; linarith]

/-- Global variational optimality of `gaussianIBOptProj` (Chechik--Globerson--Tishby--Weiss
Theorem 3.1) over all finite output index types `κ` and matrices `A : Matrix κ ι ℝ`. -/
theorem gaussianIBObjective_optProj_le {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (hdiff : (covU - covUY).PosSemidef) {β : ℝ} (hβ : 0 < β)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℝ) :
    gaussianIBObjective covU covUY β (gaussianIBOptProj hU hUY β) ≤
      gaussianIBObjective covU covUY β A := by
  set n := Fintype.card ι; set lam := gaussianIBEigenvalues hU hUY
  set uStar := fun j ↦ if 1 < β * (1 - lam j) then (β * (1 - lam j) - 1) / lam j else 0
  have hopt := gaussianIBObjective_optProj_eq_sum hU hUY β; dsimp only at hopt; rw [hopt]
  rcases le_or_gt β 1 with hβ1 | hβ1
  · have hu0 : ∀ j : Fin n, uStar j = 0 := fun j ↦ by
      have := gaussianIBEigenvalues_pos hU hUY j
      have := gaussianIBEigenvalues_le_one hU hUY hdiff j
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by nlinarith))
    rw [show (2⁻¹ : ℝ) * ∑ j : Fin n, ((1 - β) * Real.log (1 + uStar j) +
        β * Real.log (1 + lam j * uStar j)) = 0 by simp [hu0], gaussianIBObjective_eq_linear_comb]
    linarith [mul_nonneg (sub_nonneg.mpr hβ1) (gaussianLinearRate_nonneg hU.posSemidef A),
      mul_nonneg hβ.le (gaussianLinearRate_nonneg hUY.posSemidef A)]
  · obtain ⟨hdetU, hdetUY⟩ := sylvester_whitened_dets hU hUY A
    set B : Matrix κ (Fin n) ℝ := A * CFC.sqrt covU * (gaussianIBOrthoMatrix hU hUY)ᵀ
    have hY_psd : (Bᵀ * B).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self B
    set d : Fin n → ℝ := fun j ↦ (lam j)⁻¹
    have hd_pos : ∀ j, 0 < d j := fun j ↦ inv_pos.mpr (gaussianIBEigenvalues_pos hU hUY j)
    have hd_anti : Antitone d := fun i _ hij ↦
      inv_anti₀ (gaussianIBEigenvalues_pos hU hUY i) (monotone_gaussianIBEigenvalues hU hUY hij)
    have hfac : 1 + Bᵀ * B * Matrix.diagonal lam =
        (Matrix.diagonal d + Bᵀ * B) * Matrix.diagonal lam := by
      rw [Matrix.add_mul, Matrix.diagonal_mul_diagonal,
        show Matrix.diagonal (fun j ↦ d j * lam j) = 1 by
          rw [← Matrix.diagonal_one]; congr 1; ext j
          exact inv_mul_cancel₀ (gaussianIBEigenvalues_pos hU hUY j).ne']
    have hfied := sum_log_diag_add_eigenvaluesInc_le_log_det hd_anti hd_pos hY_psd
    set μ := eigFin hY_psd.isHermitian
    have hμ0 : ∀ i, 0 ≤ μ i := fun i ↦
      hY_psd.eigenvaluesInc_nonneg (Fin.cast (Fintype.card_fin n).symm i)
    let revEq : Fin n ≃ Fin n := Equiv.ofBijective Fin.rev Fin.rev_bijective
    have hlogUY : ∑ i : Fin n, Real.log (1 + lam i.rev * μ i) ≤
        Real.log (A * covUY * Aᵀ + 1).det := by
      have hne : ∀ j, lam j ≠ 0 := fun j ↦ (gaussianIBEigenvalues_pos hU hUY j).ne'
      have hpd := (Matrix.posDef_diagonal_iff.mpr hd_pos).add_posSemidef hY_psd
      rw [hdetUY, hfac, Matrix.det_mul, Matrix.det_diagonal,
        Real.log_mul hpd.det_pos.ne' (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j),
        Real.log_prod fun j _ ↦ hne j,
        ← Equiv.sum_comp revEq (fun j ↦ Real.log (lam j))]
      have ht : ∀ i : Fin n, Real.log (1 + lam i.rev * μ i) =
          Real.log (d i.rev + μ i) + Real.log (lam (revEq i)) := fun i ↦ by
        have h1 := add_pos_of_pos_of_nonneg (hd_pos i.rev) (hμ0 i)
        have h2 := gaussianIBEigenvalues_pos hU hUY i.rev
        rw [show revEq i = i.rev from rfl, ← Real.log_mul h1.ne' h2.ne']; congr 1
        dsimp only [d, lam]; rw [add_mul, inv_mul_cancel₀ h2.ne']; ring
      have hsum_le : ∑ i : Fin n, Real.log (1 + lam i.rev * μ i) ≤
          ∑ i : Fin n, Real.log (d i.rev + μ i) + ∑ i : Fin n, Real.log (lam (revEq i)) := by
        rw [← Finset.sum_add_distrib]
        exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ ht i)
      dsimp only [μ] at hsum_le; linarith
    have hreidx : (∑ i : Fin n, ((1 - β) * Real.log (1 + μ i) +
        β * Real.log (1 + lam i.rev * μ i))) =
        ∑ j : Fin n, ((1 - β) * Real.log (1 + μ j.rev) + β * Real.log (1 + lam j * μ j.rev)) := by
      rw [← Equiv.sum_comp revEq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change (1 - β) * Real.log (1 + μ i.rev) +
          β * Real.log (1 + lam i.rev.rev * μ i.rev) = _
        simp only [Fin.rev_rev]
    rw [gaussianIBObjective_eq_log_det]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hb1 : (1 - β) * ∑ i : Fin n, Real.log (1 + μ i) ≤
        (1 - β) * Real.log (A * covU * Aᵀ + 1).det := by
      rw [hdetU, log_det_one_add_posSemidef hY_psd]
    have hb2 := mul_le_mul_of_nonneg_left hlogUY hβ.le
    rw [Finset.mul_sum] at hb1 hb2
    have hsum := add_le_add hb1 hb2
    rw [← Finset.sum_add_distrib] at hsum
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun (j : Fin n) _ ↦
      gib_scalar_min_le β (gaussianIBEigenvalues_pos hU hUY j) (hμ0 j.rev)
    rw [← hreidx] at hs; linarith

/-- Strict suboptimality of `A = 0` above the first critical threshold `β_c(λ_{i₀}) < β`. -/
theorem gaussianIBObjective_optProj_lt_zero {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) {β : ℝ} {i₀ : Fin (Fintype.card ι)}
    (hlam₀ : gaussianIBEigenvalues hU hUY i₀ < 1)
    (hcrit₀ : gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i₀) < β) :
    gaussianIBObjective covU covUY β (gaussianIBOptProj hU hUY β) < 0 := by
  have hopt := gaussianIBObjective_optProj_eq_sum hU hUY β; dsimp only at hopt; rw [hopt]
  set lam := gaussianIBEigenvalues hU hUY
  set uStar := fun j ↦ if 1 < β * (1 - lam j) then (β * (1 - lam j) - 1) / lam j else 0
  have hact := (gaussianIBCritBeta_lt_iff hlam₀).mp hcrit₀
  have hlp := gaussianIBEigenvalues_pos hU hUY i₀
  have huS : uStar i₀ = (β * (1 - lam i₀) - 1) / lam i₀ :=
    ite_eq_left_iff.mpr fun h ↦ absurd hact h
  have huSp : 0 < uStar i₀ := huS ▸ div_pos (sub_pos.mpr hact) hlp
  have hstr : StrictAntiOn (fun t ↦ (1 - β) * Real.log (1 + t) + β * Real.log (1 + lam i₀ * t))
      (Set.Icc (0 : ℝ) (uStar i₀)) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (0 : ℝ) (uStar i₀))
      ((continuousOn_gibScalar β (lam i₀) hlp).mono Set.Icc_subset_Ici_self)
      (fun t ht ↦ (hasDerivAt_gibScalar β (lam i₀) hlp
        (by rw [interior_Icc] at ht; exact ht.1.le)).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have hm := mul_lt_mul_of_pos_left ht.2 hlp; rw [huS, mul_div_cancel₀ _ hlp.ne'] at hm
        exact div_neg_of_neg_of_pos (by linarith)
          (mul_pos (by linarith [ht.1]) (by nlinarith [ht.1]))
  have hi₀_lt : (1 - β) * Real.log (1 + uStar i₀) + β * Real.log (1 + lam i₀ * uStar i₀) <
      (1 - β) * Real.log (1 + (0 : ℝ)) + β * Real.log (1 + lam i₀ * (0 : ℝ)) :=
    hstr ⟨le_rfl, huSp.le⟩ ⟨huSp.le, le_rfl⟩ huSp
  refine mul_neg_of_pos_of_neg (by norm_num) ?_
  refine (Finset.sum_lt_sum (g := fun _ ↦ (0 : ℝ)) (fun j _ ↦ ?_)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩).trans_eq (by simp)
  · simpa [uStar] using gib_scalar_min_le β (gaussianIBEigenvalues_pos hU hUY j) le_rfl
  · dsimp only [uStar] at hi₀_lt; simpa using hi₀_lt

/-- Closed-form water-filling compression rate `I(U; T*)`. -/
theorem gaussianLinearRate_optProj {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (hdiff : (covU - covUY).PosDef) (β : ℝ) :
    gaussianLinearRate covU (gaussianIBOptProj hU hUY β) =
      2⁻¹ * ∑ i : Fin (Fintype.card ι) with
        gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) < β,
        Real.log ((β - 1) * (1 - gaussianIBEigenvalues hU hUY i) /
          gaussianIBEigenvalues hU hUY i) := by
  obtain ⟨hlogU, _⟩ := optProj_log_det_formulas hU hUY β; dsimp only at hlogU
  rw [gaussianLinearRate_def, hlogU, Finset.sum_filter]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hl1 := gaussianIBEigenvalues_lt_one hU hUY hdiff i
  by_cases hcrit : gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) < β
  · have hact := (gaussianIBCritBeta_lt_iff hl1).mp hcrit
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcrit h,
      ite_eq_left_iff.mpr fun h ↦ absurd hact h]
    congr 1; field_simp [(gaussianIBEigenvalues_pos hU hUY i).ne']; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcrit,
      ite_eq_right_iff.mpr fun h ↦
        absurd h (not_lt.mpr ((le_gaussianIBCritBeta_iff hl1).mp (not_lt.mp hcrit)))]
    simp

/-- Closed-form water-filling relevant information `I(T*; Y)`. -/
theorem gaussianLinearRelInfo_optProj {covU covUY : Matrix ι ι ℝ} (hU : covU.PosDef)
    (hUY : covUY.PosDef) (hdiff : (covU - covUY).PosDef) (β : ℝ) :
    gaussianLinearRelInfo covU covUY (gaussianIBOptProj hU hUY β) =
      -(2⁻¹ * ∑ i : Fin (Fintype.card ι) with
        gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) < β,
        Real.log (gaussianIBEigenvalues hU hUY i * β / (β - 1))) := by
  obtain ⟨hlogU, hlogUY⟩ := optProj_log_det_formulas hU hUY β; dsimp only at hlogU hlogUY
  set lam := gaussianIBEigenvalues hU hUY
  rw [gaussianLinearRelInfo_def, gaussianLinearRate_def, gaussianLinearRate_def, hlogU, hlogUY,
    ← mul_sub, ← Finset.sum_sub_distrib, ← mul_neg, ← Finset.sum_neg_distrib, Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlp := gaussianIBEigenvalues_pos hU hUY i
  have hne : lam i ≠ 0 := hlp.ne'
  have hl1 := gaussianIBEigenvalues_lt_one hU hUY hdiff i
  by_cases hcrit : gaussianIBCritBeta (lam i) < β
  · have hact := (gaussianIBCritBeta_lt_iff hl1).mp hcrit
    have h1m : 0 < 1 - lam i := sub_pos.mpr hl1; have hβ1 : 0 < β - 1 := by nlinarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcrit h, ite_eq_left_iff.mpr fun h ↦ absurd hact h]
    have h1 : 1 + (β * (1 - lam i) - 1) / lam i = (β - 1) * (1 - lam i) / lam i := by
      field_simp [hne]; ring
    have h2 : 1 + lam i * ((β * (1 - lam i) - 1) / lam i) = β * (1 - lam i) := by
      rw [mul_div_cancel₀ _ hne]; ring
    rw [← Real.log_div (by rw [h1]; positivity) (by rw [h2]; positivity), h1, h2,
      ← Real.log_inv]
    congr 1; field_simp [hne, hβ1.ne', h1m.ne']
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcrit,
      ite_eq_right_iff.mpr fun h ↦
        absurd h (not_lt.mpr ((le_gaussianIBCritBeta_iff hl1).mp (not_lt.mp hcrit)))]
    simp

end SpectralSolver

/-! ### 3. Concrete Two-Dimensional Phase-Transition Witnesses -/

section FinTwoWitnesses

private lemma finTwo_witness_of_symMatrix {covU covUY : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : covU.PosDef) (hUY : covUY.PosDef) (hdiff : (covU - covUY).PosDef)
    (hsym : gaussianIBSymMatrix covU covUY = Matrix.diagonal ![1 / 4, 1 / 2]) :
    gaussianIBEigenvalues hU hUY 0 = 1 / 4 ∧ gaussianIBEigenvalues hU hUY 1 = 1 / 2 ∧
      gaussianIBCritBeta (gaussianIBEigenvalues hU hUY 0) = 4 / 3 ∧
      gaussianIBCritBeta (gaussianIBEigenvalues hU hUY 1) = 2 ∧
      (gaussianIBOptProj hU hUY (4 / 3)).rank = 0 ∧ (gaussianIBOptProj hU hUY (5 / 3)).rank = 1 ∧
      (gaussianIBOptProj hU hUY 3).rank = 2 ∧
      gaussianIBObjective covU covUY (5 / 3) (gaussianIBOptProj hU hUY (5 / 3)) <
        gaussianIBObjective covU covUY (5 / 3) (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hmono : Monotone (![1 / 4, 1 / 2] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all; norm_num
  let hM : (gaussianIBSymMatrix covU covUY).IsHermitian :=
    (posDef_gaussianIBSymMatrix hU hUY).isHermitian
  have hD := diagonal_isHermitian_real (![1 / 4, 1 / 2] : Fin 2 → ℝ)
  have hl0 : gaussianIBEigenvalues hU hUY 0 = 1 / 4 := by
    rw [gaussianIBEigenvalues_def, congrFun (hM.eigenvaluesInc_congr hsym hD) 0,
      hD.eigenvaluesInc_diagonal hmono 0]; simp
  have hl1 : gaussianIBEigenvalues hU hUY 1 = 1 / 2 := by
    rw [gaussianIBEigenvalues_def, congrFun (hM.eigenvaluesInc_congr hsym hD) 1,
      hD.eigenvaluesInc_diagonal hmono 1]
    change (![1 / 4, 1 / 2] : Fin 2 → ℝ) 1 = 1 / 2; norm_num
  have hc0 : gaussianIBCritBeta (gaussianIBEigenvalues hU hUY 0) = 4 / 3 := by
    rw [hl0, gaussianIBCritBeta_def]; norm_num
  have hc1 : gaussianIBCritBeta (gaussianIBEigenvalues hU hUY 1) = 2 := by
    rw [hl1, gaussianIBCritBeta_def]; norm_num
  have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hc_eval : ∀ i : Fin (Fintype.card (Fin 2)),
      gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) =
        if i = 0 then 4 / 3 else 2 := fun i ↦ by
    rcases i with ⟨_ | _ | n, hi⟩
    · exact hc0
    · exact hc1
    · exfalso; rw [hcard2] at hi; omega
  refine ⟨hl0, hl1, hc0, hc1, ?_, ?_, ?_, ?_⟩
  · rw [rank_gaussianIBOptProj hU hUY hdiff]
    have : IsEmpty {i : Fin (Fintype.card (Fin 2)) //
        gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) < 4 / 3} := ⟨fun ⟨i, hi⟩ ↦ by
      rw [hc_eval i] at hi; split_ifs at hi <;> norm_num at hi⟩
    exact Fintype.card_eq_zero
  · rw [rank_gaussianIBOptProj hU hUY hdiff, Fintype.card_subtype,
      show (Finset.univ.filter fun i : Fin (Fintype.card (Fin 2)) ↦
        gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) < 5 / 3) = {0} by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          hc_eval i]; split_ifs with h <;> simp_all <;> norm_num,
      Finset.card_singleton]
  · rw [rank_gaussianIBOptProj hU hUY hdiff, Fintype.card_subtype,
      show (Finset.univ.filter fun i : Fin (Fintype.card (Fin 2)) ↦
        gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) < 3) = Finset.univ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hc_eval i]
        split_ifs <;> norm_num,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  · rw [gaussianIBObjective_zero]
    exact gaussianIBObjective_optProj_lt_zero hU hUY (by rw [hl0]; norm_num)
      (by rw [hc0]; norm_num)

/-- Two-dimensional diagonal phase-transition witness on `Fin 2`. -/
theorem gaussianIB_diagonal_finTwo_witness :
    let covU : Matrix (Fin 2) (Fin 2) ℝ := 1
    let covUY : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1 / 2]
    ∃ (hU : covU.PosDef) (hUY : covUY.PosDef), (covU - covUY).PosDef ∧
      gaussianIBEigenvalues hU hUY 0 = 1 / 4 ∧ gaussianIBEigenvalues hU hUY 1 = 1 / 2 ∧
      gaussianIBCritBeta (gaussianIBEigenvalues hU hUY 0) = 4 / 3 ∧
      gaussianIBCritBeta (gaussianIBEigenvalues hU hUY 1) = 2 ∧
      (gaussianIBOptProj hU hUY (4 / 3)).rank = 0 ∧ (gaussianIBOptProj hU hUY (5 / 3)).rank = 1 ∧
      (gaussianIBOptProj hU hUY 3).rank = 2 ∧
      gaussianIBObjective covU covUY (5 / 3) (gaussianIBOptProj hU hUY (5 / 3)) <
        gaussianIBObjective covU covUY (5 / 3) (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro covU covUY; have hU : covU.PosDef := Matrix.PosDef.one
  have hUY : covUY.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hdiff : (covU - covUY).PosDef := by
    rw [show covU - covUY = Matrix.diagonal ![3 / 4, 1 / 2] by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [covU, covUY]]
    exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hsqrt1 : CFC.sqrt covU = 1 :=
    (CFC.sqrt_eq_iff covU 1 hU.posSemidef.nonneg Matrix.PosDef.one.posSemidef.nonneg).mpr
      (Matrix.mul_one 1)
  exact ⟨hU, hUY, hdiff, finTwo_witness_of_symMatrix hU hUY hdiff (by
    rw [gaussianIBSymMatrix_def, hsqrt1, inv_one, Matrix.one_mul, Matrix.mul_one])⟩

private lemma posDef_conj_diag_finTwo {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hinj : Function.Injective (fun v : Fin 2 → ℝ ↦ v ᵥ* C)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (C * Matrix.diagonal ![a, b] * Cᵀ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.posDef_diagonal_iff.mpr
    (fun i : Fin 2 ↦ by fin_cases i <;> simp [ha, hb]) :
      (Matrix.diagonal (![a, b] : Fin 2 → ℝ)).PosDef).mul_mul_conjTranspose_same hinj

/-- Two-dimensional correlated (non-diagonal) phase-transition witness on `Fin 2`. -/
theorem gaussianIB_correlated_finTwo_witness :
    let covU : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![10, 6], ![6, 10]]
    let covUY : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![11 / 4, 9 / 4], ![9 / 4, 19 / 4]]
    ∃ (hU : covU.PosDef) (hUY : covUY.PosDef), (covU - covUY).PosDef ∧
      gaussianIBEigenvalues hU hUY 0 = 1 / 4 ∧ gaussianIBEigenvalues hU hUY 1 = 1 / 2 ∧
      gaussianIBCritBeta (gaussianIBEigenvalues hU hUY 0) = 4 / 3 ∧
      gaussianIBCritBeta (gaussianIBEigenvalues hU hUY 1) = 2 ∧
      (gaussianIBOptProj hU hUY (4 / 3)).rank = 0 ∧ (gaussianIBOptProj hU hUY (5 / 3)).rank = 1 ∧
      (gaussianIBOptProj hU hUY 3).rank = 2 ∧
      gaussianIBObjective covU covUY (5 / 3) (gaussianIBOptProj hU hUY (5 / 3)) <
        gaussianIBObjective covU covUY (5 / 3) (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro covU covUY; let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 3]]
  have hCtr : Cᵀ = C := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hinj : Function.Injective (fun v : Fin 2 → ℝ ↦ v ᵥ* C) := fun x y hxy ↦ by
    have h0 := congrFun hxy 0; have h1 := congrFun hxy 1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, C, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  have hC_pd : C.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hCtr], fun x hx ↦ by
      have : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h0; push Not at h0; exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, C, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, star_trivial]
      rcases this with hne | hne
      · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hne
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hne
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]⟩
  have hCC : C * C = covU := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, C, covU] <;> norm_num
  have hU : covU.PosDef := by
    rw [show covU = C * Matrix.diagonal ![1, 1] * Cᵀ by
      rw [hCtr, show Matrix.diagonal (![1, 1] : Fin 2 → ℝ) = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp, Matrix.mul_one, hCC]]
    exact posDef_conj_diag_finTwo hinj zero_lt_one zero_lt_one
  have hUY : covUY.PosDef := by
    rw [show covUY = C * Matrix.diagonal ![1 / 4, 1 / 2] * Cᵀ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, C, covUY] <;>
          norm_num]
    exact posDef_conj_diag_finTwo hinj (by norm_num) (by norm_num)
  have hdiff : (covU - covUY).PosDef := by
    rw [show covU - covUY = C * Matrix.diagonal ![3 / 4, 1 / 2] * Cᵀ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, C, covU, covUY] <;>
          norm_num]
    exact posDef_conj_diag_finTwo hinj (by norm_num) (by norm_num)
  refine ⟨hU, hUY, hdiff, finTwo_witness_of_symMatrix hU hUY hdiff ?_⟩
  rw [gaussianIBSymMatrix_def,
    (CFC.sqrt_eq_iff covU C hU.posSemidef.nonneg hC_pd.posSemidef.nonneg).mpr hCC,
    show C⁻¹ = Matrix.of ![![3 / 8, -(1 / 8)], ![-(1 / 8), 3 / 8]] from
      Matrix.inv_eq_right_inv (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, C] <;> norm_num)]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, covUY] <;> norm_num

end FinTwoWitnesses

end InformationTheory
