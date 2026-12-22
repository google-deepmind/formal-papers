module

public import PaperLib.Analysis.Matrix.RealExponential
public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Schur–Sylvester Determinants, Exponential-Difference Blocks, and Oscillatory Block Exponentials

Reusable matrix-analytic infrastructure for volume-preserving, oscillatory, and damped-oscillatory
exponential time integrators on top of `Mathlib.LinearAlgebra.Matrix.SchurComplement`,
`PaperLib.LinearAlgebra.Matrix.BlockDeterminant`, `PaperLib.Analysis.Matrix.RealExponential`,
and `PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries`:

1. Schur–Sylvester ratios, scalar-weighted Weinstein–Aronszajn commutation, commuting two-stage
   block determinants, and real matrix exponential symmetry/trace identities (`Matrix`).
2. Stacked block matrix calculus, stage equivalences, and $E(hK)$ (`NumericalAnalysis`).
3. Unit-interval Duhamel formula and `2 × 2` damped-drift, oscillatory, and damped-oscillatory
   block exponentials with concrete `Fin 2` witnesses (`NumericalAnalysis`).

## Main declarations

* `Matrix`: `det_sub_mul_inv_mul_eq_div`, `det_add_mul_inv_mul_eq_div`,
  `det_one_sub_smul_mul_comm`, `det_one_add_smul_mul_comm`, `det_fromBlocks_two_stage_sub`,
  `det_fromBlocks_two_stage_add`, `det_fromBlocks_two_stage_sub_one`,
  `det_fromBlocks_two_stage_add_one`, `det_exp_smul_ne_neg_one`, `mul_exp_smul_mul_inv`,
  `exp_smul_transpose`, `conj_exp_smul_eq_of_conj_neg_transpose`,
  `det_exp_smul_eq_one_of_conj_neg_transpose`, `conj_exp_smul_eq_of_conj_neg`,
  `det_exp_smul_eq_one_of_conj_neg`, `det_exp_fromBlocks_zero`,
  `trace_mul_eq_zero_of_skew_of_symm`, `det_exp_smul_mul_eq_one_of_skew_of_symm`,
  `trace_eq_zero_of_det_one_add_half_smul_eq_sub`,
  `det_exp_smul_eq_one_of_det_one_add_half_smul_eq_sub`.
* `NumericalAnalysis` (blocks & $E(hK)$): `blockMatrixOf`, `blockDiagMatrix`, `rowBlockMatrix`,
  `colBlockMatrix`, `diagScalarBlockMatrix`, `finOneStageEquiv`, `finTwoProdEquivSum`,
  `stageSumEquiv`, `det_blockDiagMatrix`, `det_conj_blockDiagMatrix`,
  `diagScalarBlockMatrix_mul_blockMatrixOf_mul_blockDiagMatrix_mul_inv`, `det_blockMatrixOf_one`,
  `det_blockMatrixOf_two`, `det_blockMatrixOf_fromBlocks_zero_upper`, `expDiffBlock`,
  `expDiffMatrix`, `expDiffBlock_mul_expDiffBlock`, `expDiffBlock_fromBlocks_zero`,
  `conj_expDiffBlock_eq_of_conj_neg_transpose`, `transpose_expDiffBlock_neg_transpose`,
  `expDiffMatrix_neg_transpose_transpose`, `expDiffBlock_mul_skew_eq`.
* `NumericalAnalysis` (Duhamel & `2 × 2` exponentials):
  `semilinear_variation_of_constants_unitInterval`, `exp_fromBlocks_zero_one_zero`, `oscPhi0`,
  `oscPhi1`, `exp_fromBlocks_oscillatory`, `matrixCosh`, `matrixSinh`, `dampedOscBlock11`–`22`,
  `exp_fromBlocks_damped_oscillatory`, `exists_oscPhi_fin_two_witness`,
  `exists_dampedOsc_fin_two_witness`.
-/

@[expose] public section

open scoped Matrix

private lemma exp_apply_hasSum_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * (M ^ k) i j) (NormedSpace.exp M i j) :=
  (Matrix.exp_series_hasSum_exp_apply M i j).congr_fun fun _ ↦ by simp [Rat.smul_def]

/-! ### 1. Schur–Sylvester Ratios, Two-Stage Block Determinants, and Exponential Identities -/

namespace Matrix

section SchurSylvester
variable {m n K : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K]

/-- Schur–Sylvester determinant ratio (subtraction form) over any field `K`. -/
theorem det_sub_mul_inv_mul_eq_div {U : Matrix m m K} {V : Matrix m n K}
    {W : Matrix n m K} {X : Matrix n n K} (hU : U.det ≠ 0) (hX : X.det ≠ 0) :
    (X - W * U⁻¹ * V).det = X.det * (U - V * X⁻¹ * W).det / U.det := by
  let _ : Invertible U.det := invertibleOfNonzero hU
  let _ : Invertible X.det := invertibleOfNonzero hX
  let _ : Invertible U := Matrix.invertibleOfDetInvertible U
  let _ : Invertible X := Matrix.invertibleOfDetInvertible X
  have h1 := Matrix.det_fromBlocks₁₁ U V W X
  have h2 := Matrix.det_fromBlocks₂₂ U V W X
  rw [Matrix.invOf_eq_nonsing_inv] at h1 h2
  rw [eq_div_iff hU, mul_comm, ← h1, h2]

/-- Schur–Sylvester determinant ratio (addition form) over any field `K`. -/
theorem det_add_mul_inv_mul_eq_div {U : Matrix m m K} {V : Matrix m n K}
    {W : Matrix n m K} {X : Matrix n n K} (hU : U.det ≠ 0) (hX : X.det ≠ 0) :
    (X + W * U⁻¹ * V).det = X.det * (U + V * X⁻¹ * W).det / U.det := by
  simpa [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add] using
    det_sub_mul_inv_mul_eq_div (U := U) (V := V) (W := -W) (X := X) hU hX

end SchurSylvester

section TwoStageCommutingDet
variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- Scalar-weighted Weinstein–Aronszajn identity (subtraction form). -/
theorem det_one_sub_smul_mul_comm (h : R) (A : Matrix m n R) (B : Matrix n m R) :
    (1 - h • (A * B)).det = (1 - h • (B * A)).det := by
  rw [← Matrix.smul_mul, Matrix.det_one_sub_mul_comm, Matrix.mul_smul]

/-- Scalar-weighted Weinstein–Aronszajn identity (addition form). -/
theorem det_one_add_smul_mul_comm (h : R) (A : Matrix m n R) (B : Matrix n m R) :
    (1 + h • (A * B)).det = (1 + h • (B * A)).det := by
  rw [← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul]

/-- Two-stage commuting block determinant (subtraction form) whenever `Commute J₀ E₁₀`. -/
theorem det_fromBlocks_two_stage_sub (h a₀₀ a₀₁ a₁₀ a₁₁ : R)
    {J₀ J₁ E₀₁ E₁₀ : Matrix n n R} (hcomm : Commute J₀ E₁₀) :
    (fromBlocks (1 - (h * a₀₀) • J₀) (-(h * a₀₁) • (E₀₁ * J₁))
      (-(h * a₁₀) • (E₁₀ * J₀)) (1 - (h * a₁₁) • J₁)).det =
      ((1 - (h * a₀₀) • J₀) * (1 - (h * a₁₁) • J₁) -
        (h ^ 2 * (a₁₀ * a₀₁)) • (E₁₀ * J₀ * E₀₁ * J₁)).det := by
  have hAC : Commute (1 - (h * a₀₀) • J₀) (-(h * a₁₀) • (E₁₀ * J₀)) := by
    have hJE : Commute J₀ (E₁₀ * J₀) := by
      rw [Commute, SemiconjBy, ← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc]
    exact ((Commute.one_left _).sub_left (hJE.smul_left (h * a₀₀))).smul_right (-(h * a₁₀))
  rw [det_fromBlocks_of_commute_left hAC]; congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc (E₁₀ * J₀)]; congr 1; ring

/-- Two-stage commuting block determinant (addition form) whenever `Commute J₀ E₁₀`. -/
theorem det_fromBlocks_two_stage_add (h a₀₀ a₀₁ a₁₀ a₁₁ : R)
    {J₀ J₁ E₀₁ E₁₀ : Matrix n n R} (hcomm : Commute J₀ E₁₀) :
    (fromBlocks (1 + (h * a₀₀) • J₀) ((h * a₀₁) • (E₀₁ * J₁))
      ((h * a₁₀) • (E₁₀ * J₀)) (1 + (h * a₁₁) • J₁)).det =
      ((1 + (h * a₀₀) • J₀) * (1 + (h * a₁₁) • J₁) -
        (h ^ 2 * (a₁₀ * a₀₁)) • (E₁₀ * J₀ * E₀₁ * J₁)).det := by
  simpa [neg_mul, neg_smul, sub_neg_eq_add, neg_sq] using
    det_fromBlocks_two_stage_sub (-h) a₀₀ a₀₁ a₁₀ a₁₁ (J₁ := J₁) (E₀₁ := E₀₁) hcomm

/-- Unconditional two-stage block determinant (subtraction form) for `E₀₁ = E₁₀ = 1`. -/
theorem det_fromBlocks_two_stage_sub_one (h a₀₀ a₀₁ a₁₀ a₁₁ : R) (J₀ J₁ : Matrix n n R) :
    (fromBlocks (1 - (h * a₀₀) • J₀) (-(h * a₀₁) • J₁)
      (-(h * a₁₀) • J₀) (1 - (h * a₁₁) • J₁)).det =
      ((1 - (h * a₀₀) • J₀) * (1 - (h * a₁₁) • J₁) -
        (h ^ 2 * (a₁₀ * a₀₁)) • (J₀ * J₁)).det := by
  simpa [Matrix.one_mul, Matrix.mul_one] using
    det_fromBlocks_two_stage_sub h a₀₀ a₀₁ a₁₀ a₁₁ (J₁ := J₁) (E₀₁ := 1) (E₁₀ := 1)
      (Commute.one_right J₀)

/-- Unconditional two-stage block determinant (addition form) for `E₀₁ = E₁₀ = 1`. -/
theorem det_fromBlocks_two_stage_add_one (h a₀₀ a₀₁ a₁₀ a₁₁ : R) (J₀ J₁ : Matrix n n R) :
    (fromBlocks (1 + (h * a₀₀) • J₀) ((h * a₀₁) • J₁)
      ((h * a₁₀) • J₀) (1 + (h * a₁₁) • J₁)).det =
      ((1 + (h * a₀₀) • J₀) * (1 + (h * a₁₁) • J₁) -
        (h ^ 2 * (a₁₀ * a₀₁)) • (J₀ * J₁)).det := by
  simpa [Matrix.one_mul, Matrix.mul_one] using
    det_fromBlocks_two_stage_add h a₀₀ a₀₁ a₁₀ a₁₁ (J₁ := J₁) (E₀₁ := 1) (E₁₀ := 1)
      (Commute.one_right J₀)

end TwoStageCommutingDet

section SkewSymmTrace

/-- Product of skew-symmetric `J` (`Jᵀ = -J`) and symmetric `S` (`Sᵀ = S`) is traceless. -/
theorem trace_mul_eq_zero_of_skew_of_symm {n R : Type*} [Fintype n] [CommRing R]
    [NoZeroDivisors R] [CharZero R] {J S : Matrix n n R} (hJ : Jᵀ = -J) (hS : Sᵀ = S) :
    (J * S).trace = 0 := by
  have h1 : (J * S).trace = -(J * S).trace := by
    calc (J * S).trace = (J * S)ᵀ.trace := (Matrix.trace_transpose _).symm
      _ = (Sᵀ * Jᵀ).trace := by rw [transpose_mul]
      _ = -(J * S).trace := by rw [hS, hJ, Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  exact (mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h1)).resolve_left
    two_ne_zero

end SkewSymmTrace

section RealMatrixExp
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The determinant of a real scaled matrix exponential is never `-1`. -/
theorem det_exp_smul_ne_neg_one (h : ℝ) (K : Matrix n n ℝ) :
    (NormedSpace.exp (h • K)).det ≠ -1 := by linarith [det_exp_pos (h • K)]

/-- Conjugation of a real scaled matrix exponential by an invertible matrix `P`. -/
theorem mul_exp_smul_mul_inv {P K : Matrix n n ℝ} (hP : IsUnit P.det) (h : ℝ) :
    P * NormedSpace.exp (h • K) * P⁻¹ = NormedSpace.exp (h • (P * K * P⁻¹)) := by
  rw [← Matrix.exp_conj P (h • K) ((Matrix.isUnit_iff_isUnit_det P).mpr hP),
    Matrix.mul_smul, Matrix.smul_mul]

/-- Transposition commutes with taking the scaled matrix exponential. -/
theorem exp_smul_transpose (h : ℝ) (K : Matrix n n ℝ) :
    (NormedSpace.exp (h • K))ᵀ = NormedSpace.exp (h • Kᵀ) := by
  rw [← Matrix.exp_transpose, transpose_smul]

private lemma det_exp_smul_eq_one_of_trace_neg {P K : Matrix n n ℝ} (hP : IsUnit P.det)
    (htr : (P * K * P⁻¹).trace = -K.trace) (h : ℝ) : (NormedSpace.exp (h • K)).det = 1 := by
  have h1 : (P * K * P⁻¹).trace = K.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
  rw [Matrix.det_exp, Matrix.trace_smul, show K.trace = 0 by linarith, smul_zero,
    NormedSpace.exp_zero]

/-- If `P * K * P⁻¹ = -Kᵀ` for invertible `P`, then `P * exp (h • K) * P⁻¹ = exp ((-h) • Kᵀ)`. -/
theorem conj_exp_smul_eq_of_conj_neg_transpose {P K : Matrix n n ℝ} (hP : IsUnit P.det)
    (hK : P * K * P⁻¹ = -Kᵀ) (h : ℝ) :
    P * NormedSpace.exp (h • K) * P⁻¹ = NormedSpace.exp ((-h) • Kᵀ) := by
  rw [mul_exp_smul_mul_inv hP h, hK, smul_neg, neg_smul]

/-- If `P * K * P⁻¹ = -Kᵀ` for invertible `P`, then `(exp (h • K)).det = 1`. -/
theorem det_exp_smul_eq_one_of_conj_neg_transpose {P K : Matrix n n ℝ} (hP : IsUnit P.det)
    (hK : P * K * P⁻¹ = -Kᵀ) (h : ℝ) : (NormedSpace.exp (h • K)).det = 1 :=
  det_exp_smul_eq_one_of_trace_neg hP (by rw [hK, Matrix.trace_neg, Matrix.trace_transpose]) h

/-- If `P * K * P⁻¹ = -K` for invertible `P`, then `P * exp (h • K) * P⁻¹ = exp ((-h) • K)`. -/
theorem conj_exp_smul_eq_of_conj_neg {P K : Matrix n n ℝ} (hP : IsUnit P.det)
    (hK : P * K * P⁻¹ = -K) (h : ℝ) :
    P * NormedSpace.exp (h • K) * P⁻¹ = NormedSpace.exp ((-h) • K) := by
  rw [mul_exp_smul_mul_inv hP h, hK, smul_neg, neg_smul]

/-- If `P * K * P⁻¹ = -K` for invertible `P`, then `(exp (h • K)).det = 1`. -/
theorem det_exp_smul_eq_one_of_conj_neg {P K : Matrix n n ℝ} (hP : IsUnit P.det)
    (hK : P * K * P⁻¹ = -K) (h : ℝ) : (NormedSpace.exp (h • K)).det = 1 :=
  det_exp_smul_eq_one_of_trace_neg hP (by rw [hK, Matrix.trace_neg]) h

/-- Determinant of the exponential of a block-diagonal `2 × 2` real matrix. -/
theorem det_exp_fromBlocks_zero (K₁ : Matrix m m ℝ) (K₂ : Matrix n n ℝ) (h : ℝ) :
    (NormedSpace.exp (h • Matrix.fromBlocks K₁ (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) K₂)).det =
      (NormedSpace.exp (h • K₁)).det * (NormedSpace.exp (h • K₂)).det := by
  rw [fromBlocks_smul, smul_zero, smul_zero, Matrix.exp_fromBlocks_diagonal, det_fromBlocks_zero₂₁]

/-- For skew-symmetric `J` and symmetric `S` in `Matrix n n ℝ`, `(exp (h • (J * S))).det = 1`. -/
theorem det_exp_smul_mul_eq_one_of_skew_of_symm {J S : Matrix n n ℝ}
    (hJ : Jᵀ = -J) (hS : Sᵀ = S) (h : ℝ) : (NormedSpace.exp (h • (J * S))).det = 1 := by
  rw [Matrix.det_exp, Matrix.trace_smul, trace_mul_eq_zero_of_skew_of_symm hJ hS,
    smul_zero, NormedSpace.exp_zero]

/-- If `(1 + (h / 2) • L).det = (1 - (h / 2) • L).det` for all `h > 0`, then `L.trace = 0`. -/
theorem trace_eq_zero_of_det_one_add_half_smul_eq_sub {L : Matrix n n ℝ}
    (hdet : ∀ h : ℝ, 0 < h → (1 + (h / 2) • L).det = (1 - (h / 2) • L).det) : L.trace = 0 := by
  have heval_charpolyRev (M : Matrix n n ℝ) (t : ℝ) :
      Polynomial.eval t M.charpolyRev = (1 - t • M).det := by
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij] <;> ring
  let p : Polynomial ℝ := (-L).charpolyRev - L.charpolyRev
  have hp_zero : p = 0 := by
    by_contra hpne
    have hsub : Set.Ioi (0 : ℝ) ⊆ {t : ℝ | p.IsRoot t} := fun t ht ↦ by
      have ht' : (0 : ℝ) < t := ht
      change Polynomial.eval t ((-L).charpolyRev - L.charpolyRev) = 0
      rw [Polynomial.eval_sub, heval_charpolyRev, heval_charpolyRev, smul_neg, sub_neg_eq_add]
      have h2t := hdet (2 * t) (by linarith)
      rw [show (2 * t) / 2 = t by ring] at h2t; exact sub_eq_zero.mpr h2t
    exact (Set.Ioi_infinite (0 : ℝ)) ((Polynomial.finite_setOfPred_isRoot hpne).subset hsub)
  have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff 1) hp_zero
  simp only [p, Polynomial.coeff_sub, Matrix.coeff_charpolyRev_eq_neg_trace, Matrix.trace_neg,
    neg_neg, Polynomial.coeff_zero] at hcoeff
  linarith

/-- If `(1 + (h / 2) • L).det = (1 - (h / 2) • L).det` for all `h > 0`, then
`(exp (h • L)).det = 1`. -/
theorem det_exp_smul_eq_one_of_det_one_add_half_smul_eq_sub {L : Matrix n n ℝ}
    (hdet : ∀ h : ℝ, 0 < h → (1 + (h / 2) • L).det = (1 - (h / 2) • L).det) (h : ℝ) :
    (NormedSpace.exp (h • L)).det = 1 := by
  rw [Matrix.det_exp, Matrix.trace_smul, trace_eq_zero_of_det_one_add_half_smul_eq_sub hdet,
    smul_zero, NormedSpace.exp_zero]

end RealMatrixExp

end Matrix

/-! ### 2. Stacked Block Matrix Calculus and Exponential-Difference Matrix $E(hK)$ -/

namespace NumericalAnalysis

section StackedBlockDefs
variable {s n R : Type*}

/-- Assemble an `s × s` family of `n × n` matrices into a `(s × n) × (s × n)` block matrix. -/
def blockMatrixOf (M : s → s → Matrix n n R) : Matrix (s × n) (s × n) R :=
  Matrix.of fun p q ↦ M p.1 q.1 p.2 q.2

theorem blockMatrixOf_def (M : s → s → Matrix n n R) :
    blockMatrixOf M = Matrix.of fun p q ↦ M p.1 q.1 p.2 q.2 := rfl

@[simp, grind =] theorem blockMatrixOf_apply (M : s → s → Matrix n n R) (p q : s × n) :
    blockMatrixOf M p q = M p.1 q.1 p.2 q.2 := rfl

/-- Assemble an `s`-indexed family of `n × n` matrices as a block-diagonal matrix. -/
def blockDiagMatrix [DecidableEq s] [Zero R] (D : s → Matrix n n R) : Matrix (s × n) (s × n) R :=
  blockMatrixOf fun i j ↦ if i = j then D i else 0

theorem blockDiagMatrix_def [DecidableEq s] [Zero R] (D : s → Matrix n n R) :
    blockDiagMatrix D = blockMatrixOf fun i j ↦ if i = j then D i else 0 := rfl

@[simp, grind =] theorem blockDiagMatrix_apply [DecidableEq s] [Zero R] (D : s → Matrix n n R)
    (p q : s × n) : blockDiagMatrix D p q = if p.1 = q.1 then D p.1 p.2 q.2 else 0 := by
  by_cases h : p.1 = q.1 <;> simp [blockDiagMatrix, h]

/-- Assemble an `s`-indexed family of `n × n` matrices into a horizontal `n × (s × n)` matrix. -/
def rowBlockMatrix (R_blk : s → Matrix n n R) : Matrix n (s × n) R :=
  Matrix.of fun k q ↦ R_blk q.1 k q.2

theorem rowBlockMatrix_def (R_blk : s → Matrix n n R) :
    rowBlockMatrix R_blk = Matrix.of fun k q ↦ R_blk q.1 k q.2 := rfl

@[simp, grind =] theorem rowBlockMatrix_apply (R_blk : s → Matrix n n R) (k : n) (q : s × n) :
    rowBlockMatrix R_blk k q = R_blk q.1 k q.2 := rfl

/-- Assemble an `s`-indexed family of `n × n` matrices into a vertical `(s × n) × n` matrix. -/
def colBlockMatrix (C_blk : s → Matrix n n R) : Matrix (s × n) n R :=
  Matrix.of fun p l ↦ C_blk p.1 p.2 l

theorem colBlockMatrix_def (C_blk : s → Matrix n n R) :
    colBlockMatrix C_blk = Matrix.of fun p l ↦ C_blk p.1 p.2 l := rfl

@[simp, grind =] theorem colBlockMatrix_apply (C_blk : s → Matrix n n R) (p : s × n) (l : n) :
    colBlockMatrix C_blk p l = C_blk p.1 p.2 l := rfl

/-- Assemble stage weights `w : s → R` into the block-diagonal scalar matrix `diag(w i • I)`. -/
def diagScalarBlockMatrix [DecidableEq s] [DecidableEq n] [Semiring R] (w : s → R) :
    Matrix (s × n) (s × n) R := blockDiagMatrix fun i ↦ w i • (1 : Matrix n n R)

theorem diagScalarBlockMatrix_def [DecidableEq s] [DecidableEq n] [Semiring R] (w : s → R) :
    diagScalarBlockMatrix (n := n) w = blockDiagMatrix fun i ↦ w i • (1 : Matrix n n R) := rfl

@[simp, grind =] theorem diagScalarBlockMatrix_apply [DecidableEq s] [DecidableEq n] [Semiring R]
    (w : s → R) (p q : s × n) :
    diagScalarBlockMatrix w p q = if p.1 = q.1 then if p.2 = q.2 then w p.1 else 0 else 0 := by
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [diagScalarBlockMatrix, h1, h2]

@[simp] theorem blockMatrixOf_add [Add R] (M N : s → s → Matrix n n R) :
    blockMatrixOf M + blockMatrixOf N = blockMatrixOf fun i j ↦ M i j + N i j := by ext p q; rfl

@[simp] theorem blockMatrixOf_sub [Sub R] (M N : s → s → Matrix n n R) :
    blockMatrixOf M - blockMatrixOf N = blockMatrixOf fun i j ↦ M i j - N i j := by ext p q; rfl

@[simp] theorem blockMatrixOf_neg [Neg R] (M : s → s → Matrix n n R) :
    -blockMatrixOf M = blockMatrixOf fun i j ↦ -M i j := by ext p q; rfl

@[simp] theorem blockMatrixOf_smul {S : Type*} [SMul S R] (a : S) (M : s → s → Matrix n n R) :
    a • blockMatrixOf M = blockMatrixOf fun i j ↦ a • M i j := by ext p q; rfl

@[simp] theorem blockMatrixOf_transpose (M : s → s → Matrix n n R) :
    (blockMatrixOf M)ᵀ = blockMatrixOf fun i j ↦ (M j i)ᵀ := by ext p q; rfl

@[simp] theorem blockDiagMatrix_transpose [DecidableEq s] [Zero R] (D : s → Matrix n n R) :
    (blockDiagMatrix D)ᵀ = blockDiagMatrix fun i ↦ (D i)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h, Ne.symm]

@[simp] theorem blockDiagMatrix_const_one [DecidableEq s] [DecidableEq n] [Zero R] [One R] :
    blockDiagMatrix (fun _ : s ↦ (1 : Matrix n n R)) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩; by_cases h1 : i = j <;> by_cases h2 : k = l <;>
    simp [Matrix.one_apply, h1, h2]

end StackedBlockDefs

section StackedBlockMulColRow
variable {s n R : Type*} [Fintype n]

@[simp] theorem colBlockMatrix_mul_rowBlockMatrix [NonUnitalNonAssocSemiring R]
    (C_blk R_blk : s → Matrix n n R) :
    colBlockMatrix C_blk * rowBlockMatrix R_blk = blockMatrixOf fun i j ↦ C_blk i * R_blk j := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.mul_apply]
end StackedBlockMulColRow

section StackedBlockMul
variable {s n R : Type*} [Fintype s] [Fintype n]

@[simp] theorem blockMatrixOf_mul [NonUnitalNonAssocSemiring R] (M N : s → s → Matrix n n R) :
    blockMatrixOf M * blockMatrixOf N = blockMatrixOf fun i j ↦ ∑ k : s, M i k * N k j := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, blockMatrixOf_apply, Fintype.sum_prod_type, Matrix.sum_apply]

@[simp] theorem blockMatrixOf_mul_blockDiagMatrix [DecidableEq s] [NonUnitalSemiring R]
    (M : s → s → Matrix n n R) (D : s → Matrix n n R) :
    blockMatrixOf M * blockDiagMatrix D = blockMatrixOf fun i j ↦ M i j * D j := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.mul_apply, Fintype.sum_prod_type]

@[simp] theorem blockDiagMatrix_mul_blockMatrixOf [DecidableEq s] [NonUnitalSemiring R]
    (D : s → Matrix n n R) (M : s → s → Matrix n n R) :
    blockDiagMatrix D * blockMatrixOf M = blockMatrixOf fun i j ↦ D i * M i j := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.mul_apply, Fintype.sum_prod_type]

@[simp] theorem blockDiagMatrix_mul_blockDiagMatrix [DecidableEq s] [NonUnitalSemiring R]
    (D₁ D₂ : s → Matrix n n R) :
    blockDiagMatrix D₁ * blockDiagMatrix D₂ = blockDiagMatrix fun i ↦ D₁ i * D₂ i := by
  rw [blockDiagMatrix_def D₂, blockDiagMatrix_mul_blockMatrixOf, blockDiagMatrix_def]
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]

@[simp] theorem rowBlockMatrix_mul_colBlockMatrix [NonUnitalNonAssocSemiring R]
    (R_blk C_blk : s → Matrix n n R) :
    rowBlockMatrix R_blk * colBlockMatrix C_blk = ∑ i : s, R_blk i * C_blk i := by
  ext a b; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

@[simp] theorem blockMatrixOf_mul_colBlockMatrix [NonUnitalNonAssocSemiring R]
    (M : s → s → Matrix n n R) (C_blk : s → Matrix n n R) :
    blockMatrixOf M * colBlockMatrix C_blk = colBlockMatrix fun i ↦ ∑ j : s, M i j * C_blk j := by
  ext ⟨i, a⟩ b; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

@[simp] theorem rowBlockMatrix_mul_blockDiagMatrix [DecidableEq s] [NonUnitalSemiring R]
    (R_blk D : s → Matrix n n R) :
    rowBlockMatrix R_blk * blockDiagMatrix D = rowBlockMatrix fun i ↦ R_blk i * D i := by
  ext a ⟨j, b⟩; simp [Matrix.mul_apply, Fintype.sum_prod_type]

@[simp] theorem det_blockDiagMatrix [DecidableEq s] [DecidableEq n] [CommRing R]
    (D : s → Matrix n n R) : (blockDiagMatrix D).det = ∏ i : s, (D i).det := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.prodComm n s), ← Matrix.det_blockDiagonal]
  congr 1; ext ⟨a, i⟩ ⟨b, j⟩; simp [Matrix.blockDiagonal_apply]

/-- Conjugating a stacked matrix by an invertible block-diagonal matrix preserves determinant. -/
theorem det_conj_blockDiagMatrix [DecidableEq s] [DecidableEq n] [CommRing R]
    (P : s → Matrix n n R) (hP : ∀ i, IsUnit (P i).det) (X : Matrix (s × n) (s × n) R) :
    (blockDiagMatrix P * X * blockDiagMatrix fun i ↦ (P i)⁻¹).det = X.det := by
  have hmul : blockDiagMatrix P * blockDiagMatrix (fun i ↦ (P i)⁻¹) = 1 := by
    rw [blockDiagMatrix_mul_blockDiagMatrix,
      show (fun i ↦ P i * (P i)⁻¹) = fun _ ↦ (1 : Matrix n n R) from
        funext fun i ↦ Matrix.mul_nonsing_inv (P i) (hP i), blockDiagMatrix_const_one]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hmul, Matrix.det_one,
    one_mul]

/-- Scaling conjugation commutes past `blockDiagMatrix F` and rescales `M i j` by `w i * (w j)⁻¹`.
-/
theorem diagScalarBlockMatrix_mul_blockMatrixOf_mul_blockDiagMatrix_mul_inv
    {K : Type*} [DecidableEq s] [DecidableEq n] [Field K]
    (w : s → K) (M : s → s → Matrix n n K) (F : s → Matrix n n K) :
    diagScalarBlockMatrix w * (blockMatrixOf M * blockDiagMatrix F) *
        diagScalarBlockMatrix (fun i ↦ (w i)⁻¹) =
      blockMatrixOf (fun i j ↦ (w i * (w j)⁻¹) • M i j) * blockDiagMatrix F := by
  rw [diagScalarBlockMatrix_def, diagScalarBlockMatrix_def, blockMatrixOf_mul_blockDiagMatrix,
    blockDiagMatrix_mul_blockMatrixOf, blockMatrixOf_mul_blockDiagMatrix,
    blockMatrixOf_mul_blockDiagMatrix]
  congr 1; funext i j; simp [smul_smul, mul_comm]

/-- Right inverse of `diagScalarBlockMatrix w` when every stage weight `w i` is nonzero. -/
theorem diagScalarBlockMatrix_mul_inv {K : Type*} [DecidableEq s] [DecidableEq n] [Field K]
    {w : s → K} (hw : ∀ i, w i ≠ 0) :
    diagScalarBlockMatrix (n := n) w * diagScalarBlockMatrix (n := n) (fun i ↦ (w i)⁻¹) = 1 := by
  rw [diagScalarBlockMatrix_def, diagScalarBlockMatrix_def, blockDiagMatrix_mul_blockDiagMatrix,
    show (fun i ↦ (w i • (1 : Matrix n n K)) * ((w i)⁻¹ • 1)) = fun _ ↦ 1 from funext fun i ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, mul_inv_cancel₀ (hw i),
        one_smul], blockDiagMatrix_const_one]

end StackedBlockMul

section StageEquivs

/-- Canonical equivalence `Fin 1 × n ≃ n` collapsing a single stage index. -/
def finOneStageEquiv (n : Type*) : Fin 1 × n ≃ n where
  toFun := Prod.snd
  invFun i := (0, i)
  left_inv := fun ⟨a, _⟩ ↦ by fin_cases a; rfl
  right_inv _ := rfl

@[simp, grind =] theorem finOneStageEquiv_apply {n : Type*} (p : Fin 1 × n) :
    finOneStageEquiv n p = p.2 := rfl

@[simp, grind =] theorem finOneStageEquiv_symm_apply {n : Type*} (i : n) :
    (finOneStageEquiv n).symm i = (0, i) := rfl

/-- Canonical equivalence `Fin 2 × n ≃ n ⊕ n` splitting two stages into a sum type. -/
def finTwoProdEquivSum (n : Type*) : Fin 2 × n ≃ n ⊕ n where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun := Sum.elim (fun x ↦ (0, x)) (fun x ↦ (1, x))
  left_inv := fun ⟨a, _⟩ ↦ by fin_cases a <;> rfl
  right_inv := fun x ↦ by cases x <;> rfl

@[simp, grind =] theorem finTwoProdEquivSum_apply {n : Type*} (p : Fin 2 × n) :
    finTwoProdEquivSum n p = if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2 := rfl

@[simp, grind =] theorem finTwoProdEquivSum_symm_apply_inl {n : Type*} (x : n) :
    (finTwoProdEquivSum n).symm (Sum.inl x) = (0, x) := rfl

@[simp, grind =] theorem finTwoProdEquivSum_symm_apply_inr {n : Type*} (x : n) :
    (finTwoProdEquivSum n).symm (Sum.inr x) = (1, x) := rfl

/-- Canonical distributivity equivalence `s × (m ⊕ n) ≃ (s × m) ⊕ (s × n)`. -/
def stageSumEquiv (s m n : Type*) : s × (m ⊕ n) ≃ (s × m) ⊕ (s × n) where
  toFun p := p.2.elim (fun a ↦ Sum.inl (p.1, a)) (fun b ↦ Sum.inr (p.1, b))
  invFun := Sum.elim (fun p ↦ (p.1, Sum.inl p.2)) (fun p ↦ (p.1, Sum.inr p.2))
  left_inv := fun ⟨_, x⟩ ↦ by cases x <;> rfl
  right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

@[simp, grind =] theorem stageSumEquiv_apply_inl {s m n : Type*} (i : s) (a : m) :
    stageSumEquiv s m n (i, Sum.inl a) = Sum.inl (i, a) := rfl

@[simp, grind =] theorem stageSumEquiv_apply_inr {s m n : Type*} (i : s) (b : n) :
    stageSumEquiv s m n (i, Sum.inr b) = Sum.inr (i, b) := rfl

@[simp, grind =] theorem stageSumEquiv_symm_apply_inl {s m n : Type*} (p : s × m) :
    (stageSumEquiv s m n).symm (Sum.inl p) = (p.1, Sum.inl p.2) := rfl

@[simp, grind =] theorem stageSumEquiv_symm_apply_inr {s m n : Type*} (p : s × n) :
    (stageSumEquiv s m n).symm (Sum.inr p) = (p.1, Sum.inr p.2) := rfl

/-- Determinant of a `1`-stage stacked block matrix equals the determinant of its sole block. -/
theorem det_blockMatrixOf_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Fin 1 → Fin 1 → Matrix n n R) : (blockMatrixOf M).det = (M 0 0).det := by
  rw [← Matrix.det_submatrix_equiv_self (finOneStageEquiv n).symm]; congr 1

/-- Determinant of a `2`-stage stacked block matrix equals the `Matrix.fromBlocks` determinant. -/
theorem det_blockMatrixOf_two {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Fin 2 → Fin 2 → Matrix n n R) :
    (blockMatrixOf M).det = (Matrix.fromBlocks (M 0 0) (M 0 1) (M 1 0) (M 1 1)).det := by
  rw [← Matrix.det_submatrix_equiv_self (finTwoProdEquivSum n).symm]
  congr 1; ext (i | i) (j | j) <;> rfl

/-- Determinant of an `s`-stage stacked matrix of block lower-triangular `2 × 2` blocks splits. -/
theorem det_blockMatrixOf_fromBlocks_zero_upper {s m n R : Type*} [Fintype s] [DecidableEq s]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (M₁₁ : s → s → Matrix m m R) (M₂₁ : s → s → Matrix n m R) (M₂₂ : s → s → Matrix n n R) :
    (blockMatrixOf fun i j ↦ Matrix.fromBlocks (M₁₁ i j) 0 (M₂₁ i j) (M₂₂ i j)).det =
      (blockMatrixOf M₁₁).det * (blockMatrixOf M₂₂).det := by
  rw [← Matrix.det_submatrix_equiv_self (stageSumEquiv s m n).symm,
    show (blockMatrixOf fun i j ↦ Matrix.fromBlocks (M₁₁ i j) 0 (M₂₁ i j) (M₂₂ i j)).submatrix
      (stageSumEquiv s m n).symm (stageSumEquiv s m n).symm =
      Matrix.fromBlocks (blockMatrixOf M₁₁) 0 (Matrix.of fun p q ↦ M₂₁ p.1 q.1 p.2 q.2)
        (blockMatrixOf M₂₂) by ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> rfl,
    Matrix.det_fromBlocks_zero₁₂]

end StageEquivs

section ExpDiffMatrix
variable {s m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Stage-difference exponential block $E_{ij}(hK) = \exp((c_i - c_j) h K)$. -/
noncomputable def expDiffBlock (c : s → ℝ) (h : ℝ) (K : Matrix n n ℝ) (i j : s) : Matrix n n ℝ :=
  NormedSpace.exp (((c i - c j) * h) • K)

theorem expDiffBlock_def (c : s → ℝ) (h : ℝ) (K : Matrix n n ℝ) (i j : s) :
    expDiffBlock c h K i j = NormedSpace.exp (((c i - c j) * h) • K) := rfl

/-- Stacked exponential-difference block matrix $E(hK) = (\exp((c_i - c_j) h K))_{i,j}$. -/
noncomputable def expDiffMatrix (c : s → ℝ) (h : ℝ) (K : Matrix n n ℝ) :
    Matrix (s × n) (s × n) ℝ := blockMatrixOf (expDiffBlock c h K)

theorem expDiffMatrix_def (c : s → ℝ) (h : ℝ) (K : Matrix n n ℝ) :
    expDiffMatrix c h K = blockMatrixOf (expDiffBlock c h K) := rfl

@[simp, grind =] theorem expDiffMatrix_apply (c : s → ℝ) (h : ℝ) (K : Matrix n n ℝ)
    (p q : s × n) : expDiffMatrix c h K p q = expDiffBlock c h K p.1 q.1 p.2 q.2 := rfl

@[simp] theorem expDiffBlock_self (c : s → ℝ) (h : ℝ) (K : Matrix n n ℝ) (i : s) :
    expDiffBlock c h K i i = 1 := by simp [expDiffBlock]

@[simp] theorem expDiffBlock_zero_step (c : s → ℝ) (K : Matrix n n ℝ) (i j : s) :
    expDiffBlock c 0 K i j = 1 := by simp [expDiffBlock]

@[simp] theorem expDiffBlock_zero_drift (c : s → ℝ) (h : ℝ) (i j : s) :
    expDiffBlock c h (0 : Matrix n n ℝ) i j = 1 := by simp [expDiffBlock]

/-- Cocycle multiplication law for `expDiffBlock`. -/
theorem expDiffBlock_mul_expDiffBlock (c : s → ℝ) (h : ℝ) (K : Matrix n n ℝ) (i j k : s) :
    expDiffBlock c h K i j * expDiffBlock c h K j k = expDiffBlock c h K i k := by
  simp only [expDiffBlock]
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl K).smul_left _).smul_right _), ← add_smul]
  congr 2; ring

/-- `expDiffBlock` splits across block-diagonal drift matrices `fromBlocks K₁ 0 0 K₂`. -/
theorem expDiffBlock_fromBlocks_zero (c : s → ℝ) (h : ℝ) (K₁ : Matrix m m ℝ)
    (K₂ : Matrix n n ℝ) (i j : s) :
    expDiffBlock c h (Matrix.fromBlocks K₁ (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) K₂) i j =
      Matrix.fromBlocks (expDiffBlock c h K₁ i j) 0 0 (expDiffBlock c h K₂ i j) := by
  simp only [expDiffBlock, Matrix.fromBlocks_smul, smul_zero, Matrix.exp_fromBlocks_diagonal]

/-- Conjugating `expDiffBlock c h K i j` by `P` with `P * K * P⁻¹ = -Kᵀ` yields
`expDiffBlock c (-h) Kᵀ i j`. -/
theorem conj_expDiffBlock_eq_of_conj_neg_transpose {P K : Matrix n n ℝ} (hP : IsUnit P.det)
    (hK : P * K * P⁻¹ = -Kᵀ) (c : s → ℝ) (h : ℝ) (i j : s) :
    P * expDiffBlock c h K i j * P⁻¹ = expDiffBlock c (-h) Kᵀ i j := by
  simp only [expDiffBlock]; rw [Matrix.conj_exp_smul_eq_of_conj_neg_transpose hP hK, mul_neg]

/-- Transposing `expDiffBlock c (-h) Kᵀ i j` yields `expDiffBlock c h K j i`. -/
theorem transpose_expDiffBlock_neg_transpose (c : s → ℝ) (h : ℝ) (K : Matrix n n ℝ) (i j : s) :
    (expDiffBlock c (-h) Kᵀ i j)ᵀ = expDiffBlock c h K j i := by
  simp only [expDiffBlock, Matrix.exp_smul_transpose, Matrix.transpose_transpose]; congr 2; ring

/-- Transposing `expDiffMatrix c (-h) Kᵀ` recovers `expDiffMatrix c h K`. -/
theorem expDiffMatrix_neg_transpose_transpose (c : s → ℝ) (h : ℝ) (K : Matrix n n ℝ) :
    (expDiffMatrix c (-h) Kᵀ)ᵀ = expDiffMatrix c h K := by
  rw [expDiffMatrix_def, blockMatrixOf_transpose, expDiffMatrix_def]
  congr 1; funext i j; exact transpose_expDiffBlock_neg_transpose c h K j i

/-- Skew-intertwining for `expDiffBlock`: if `K * J = -J * Kᵀ`, then
`expDiffBlock c h K i j * J = J * (expDiffBlock c h K j i)ᵀ`. -/
theorem expDiffBlock_mul_skew_eq {K J : Matrix n n ℝ} (hKJ : K * J = -J * Kᵀ) (c : s → ℝ)
    (h : ℝ) (i j : s) : expDiffBlock c h K i j * J = J * (expDiffBlock c h K j i)ᵀ := by
  have hKJ' : K * J = J * (-Kᵀ) := by simpa [Matrix.mul_neg, Matrix.neg_mul] using hKJ
  simp only [expDiffBlock]
  rw [Matrix.exp_smul_mul_eq_mul_exp_smul_of_mul_eq_mul hKJ', Matrix.exp_smul_transpose, smul_neg,
    ← neg_smul]
  congr 3; ring

end ExpDiffMatrix

/-! ### 3. Unit-Interval Duhamel Formula and Oscillatory / Damped-Oscillatory Block Exponentials -/

section UnitIntervalDuhamel

/-- Unit-interval variation-of-constants formula for $y'(t) = K y(t) + g(y(t))$. -/
theorem semilinear_variation_of_constants_unitInterval {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℝ} {g : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ}
    (hy : IsSemilinearMatrixODESolution K (fun _ ↦ g) y)
    (hg : Continuous fun s ↦ g (y s)) (t : ℝ) :
    y t = NormedSpace.exp (t • K) *ᵥ y 0 +
      t • ∫ τ in (0 : ℝ)..1, NormedSpace.exp (((1 - τ) * t) • K) *ᵥ g (y (τ * t)) := by
  have hduh := ((isSemilinearMatrixODESolution_iff_duhamel hg).mp hy).2 0 t
  simp only [zero_add] at hduh; rw [hduh]; congr 1
  by_cases ht : t = 0
  · subst ht; simp
  · have hcomp := intervalIntegral.integral_comp_mul_right
      (fun s : ℝ ↦ NormedSpace.exp ((t - s) • K) *ᵥ g (y s)) (a := (0 : ℝ)) (b := (1 : ℝ)) ht
    simp only [zero_mul, one_mul] at hcomp
    have hmul := congrArg (fun v : n → ℝ ↦ t • v) hcomp
    rw [smul_inv_smul₀ ht] at hmul; rw [← hmul]; congr 1
    exact intervalIntegral.integral_congr fun τ _ ↦ by rw [show t - τ * t = (1 - τ) * t by ring]

end UnitIntervalDuhamel

section DampedDriftBlockExp
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma fromBlocks_zero_one_zero_pow (h : ℝ) (N : Matrix n n ℝ) (k : ℕ) :
    (h • Matrix.fromBlocks (0 : Matrix n n ℝ) 1 0 N) ^ (k + 1) =
      Matrix.fromBlocks 0 (h • (h • N) ^ k) 0 ((h • N) ^ (k + 1)) := by
  induction k with
  | zero => rw [zero_add, pow_one, pow_zero, pow_one, Matrix.fromBlocks_smul, smul_zero]
  | succ k ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, smul_zero, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, pow_succ]

/-- Damped-drift `2 × 2` block exponential expressed via `phiSeries`. -/
theorem exp_fromBlocks_zero_one_zero (h : ℝ) (N : Matrix n n ℝ) :
    NormedSpace.exp (h • Matrix.fromBlocks (0 : Matrix n n ℝ) 1 0 N) =
      Matrix.fromBlocks 1 (h • phiSeries 1 (h • N)) 0 (phiSeries 0 (h • N)) := by
  set M := h • Matrix.fromBlocks (0 : Matrix n n ℝ) 1 0 N
  ext (i | i) (j | j)
  · refine (exp_apply_hasSum_real M (Sum.inl i) (Sum.inl j)).unique
      ((hasSum_ite_eq 0 ((1 : Matrix n n ℝ) i j)).congr_fun fun k ↦ by
        rcases k with _ | k <;> simp [M, Matrix.one_apply, fromBlocks_zero_one_zero_pow])
  · have hshift : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * (M ^ k) (Sum.inl i) (Sum.inr j))
        ((h • phiSeries 1 (h • N)) i j) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, pow_zero, Matrix.one_apply_ne Sum.inl_ne_inr, mul_zero,
        sub_zero]
      refine ((matrix_phiSeries_entry_hasSum 1 (h • N) i j).mul_left h).congr_fun fun k ↦ ?_
      simp only [M, fromBlocks_zero_one_zero_pow, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
        smul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]; ring
    exact (exp_apply_hasSum_real M (Sum.inl i) (Sum.inr j)).unique hshift
  · refine (exp_apply_hasSum_real M (Sum.inr i) (Sum.inl j)).unique ?_
    have hterm : ∀ k : ℕ, ((k.factorial : ℝ)⁻¹) * (M ^ k) (Sum.inr i) (Sum.inl j) = 0 := fun k ↦ by
      rcases k with _ | k <;> simp [M, Matrix.one_apply_ne Sum.inr_ne_inl,
        fromBlocks_zero_one_zero_pow]
    simp [hterm]
  · rw [Matrix.fromBlocks_apply₂₂, phiSeries_zero]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq M (h • N) (Sum.inr i) (Sum.inr j) i j fun k ↦
      by rcases k with _ | k <;> simp [M, Matrix.one_apply, fromBlocks_zero_one_zero_pow]

end DampedDriftBlockExp

private lemma hasSum_entry_of_hasSum_matrix {n : Type*} {f : ℕ → Matrix n n ℝ} {S : Matrix n n ℝ}
    (hf : HasSum f S) (i j : n) : HasSum (fun l ↦ f l i j) (S i j) :=
  hf.map (⟨⟨fun A ↦ A i j, rfl⟩, fun _ _ ↦ rfl⟩ : Matrix n n ℝ →+ ℝ)
    (continuous_id.matrix_elem i j)

section OscillatoryBlockExp
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entire oscillatory cosine-like series $\phi_0(V) = \sum_{l \ge 0} \frac{(-1)^l}{(2l)!} V^l$. -/
noncomputable def oscPhi0 (V : Matrix n n ℝ) : Matrix n n ℝ :=
  ∑' l : ℕ, (((-1 : ℝ) ^ l) / ((2 * l).factorial : ℝ)) • V ^ l

theorem oscPhi0_def (V : Matrix n n ℝ) :
    oscPhi0 V = ∑' l : ℕ, (((-1 : ℝ) ^ l) / ((2 * l).factorial : ℝ)) • V ^ l := rfl

/-- Entire oscillatory sinc-like series $\phi_1(V) = \sum_{l \ge 0} \frac{(-1)^l}{(2l+1)!} V^l$. -/
noncomputable def oscPhi1 (V : Matrix n n ℝ) : Matrix n n ℝ :=
  ∑' l : ℕ, (((-1 : ℝ) ^ l) / ((2 * l + 1).factorial : ℝ)) • V ^ l

theorem oscPhi1_def (V : Matrix n n ℝ) :
    oscPhi1 V = ∑' l : ℕ, (((-1 : ℝ) ^ l) / ((2 * l + 1).factorial : ℝ)) • V ^ l := rfl

private lemma summable_oscPhi_term (m : ℕ) (V : Matrix n n ℝ) :
    Summable fun l : ℕ ↦ (((-1 : ℝ) ^ l) / ((2 * l + m).factorial : ℝ)) • V ^ l := by
  open scoped Matrix.Norms.Operator in
  refine ((NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) V).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun l ↦ ?_).of_norm
  rw [norm_smul, norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Real.norm_natCast, norm_inv, Real.norm_natCast, one_div]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Nat.cast_pos.mpr l.factorial_pos) (by exact_mod_cast Nat.factorial_le (by omega)))
    (norm_nonneg _)

/-- Unconditional summability of `oscPhi0 V`. -/
theorem summable_oscPhi0_term (V : Matrix n n ℝ) :
    Summable fun l : ℕ ↦ (((-1 : ℝ) ^ l) / ((2 * l).factorial : ℝ)) • V ^ l :=
  summable_oscPhi_term 0 V

/-- Unconditional summability of `oscPhi1 V`. -/
theorem summable_oscPhi1_term (V : Matrix n n ℝ) :
    Summable fun l : ℕ ↦ (((-1 : ℝ) ^ l) / ((2 * l + 1).factorial : ℝ)) • V ^ l :=
  summable_oscPhi_term 1 V

/-- The defining series of `oscPhi0 V` has sum `oscPhi0 V`. -/
theorem hasSum_oscPhi0 (V : Matrix n n ℝ) :
    HasSum (fun l : ℕ ↦ (((-1 : ℝ) ^ l) / ((2 * l).factorial : ℝ)) • V ^ l) (oscPhi0 V) :=
  (summable_oscPhi0_term V).hasSum

/-- The defining series of `oscPhi1 V` has sum `oscPhi1 V`. -/
theorem hasSum_oscPhi1 (V : Matrix n n ℝ) :
    HasSum (fun l : ℕ ↦ (((-1 : ℝ) ^ l) / ((2 * l + 1).factorial : ℝ)) • V ^ l) (oscPhi1 V) :=
  (summable_oscPhi1_term V).hasSum

@[simp] theorem oscPhi0_zero : oscPhi0 (0 : Matrix n n ℝ) = 1 := by
  rw [oscPhi0_def, tsum_eq_single 0 (fun _ hl ↦ by rw [zero_pow hl, smul_zero])]; simp

@[simp] theorem oscPhi1_zero : oscPhi1 (0 : Matrix n n ℝ) = 1 := by
  rw [oscPhi1_def, tsum_eq_single 0 (fun _ hl ↦ by rw [zero_pow hl, smul_zero])]; simp

/-- If `V` commutes with `W`, then `oscPhi0 V` commutes with `W`. -/
theorem commute_oscPhi0 {V W : Matrix n n ℝ} (h : Commute V W) : Commute (oscPhi0 V) W :=
  oscPhi0_def V ▸ Commute.tsum_left W fun l ↦ (h.pow_left l).smul_left _

/-- If `V` commutes with `W`, then `oscPhi1 V` commutes with `W`. -/
theorem commute_oscPhi1 {V W : Matrix n n ℝ} (h : Commute V W) : Commute (oscPhi1 V) W :=
  oscPhi1_def V ▸ Commute.tsum_left W fun l ↦ (h.pow_left l).smul_left _

private lemma oscBlock_pow_even (x : ℝ) (Ω : Matrix n n ℝ) (l : ℕ) :
    (x • Matrix.fromBlocks (0 : Matrix n n ℝ) 1 (-Ω) 0) ^ (2 * l) =
      Matrix.fromBlocks (((-1 : ℝ) ^ l) • (x ^ 2 • Ω) ^ l) 0 0
        (((-1 : ℝ) ^ l) • (x ^ 2 • Ω) ^ l) := by
  induction l with
  | zero => simp [Matrix.fromBlocks_one]
  | succ l ih =>
    have h2 : (x • Matrix.fromBlocks (0 : Matrix n n ℝ) 1 (-Ω) 0) ^ 2 =
        Matrix.fromBlocks (-(x ^ 2 • Ω)) 0 0 (-(x ^ 2 • Ω)) := by
      rw [sq, Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_multiply]; simp [smul_smul, sq]
    rw [show 2 * (l + 1) = 2 * l + 2 by omega, pow_add, ih, h2, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    have hstep : ((-1 : ℝ) ^ l) • (x ^ 2 • Ω) ^ l * -(x ^ 2 • Ω) =
        ((-1 : ℝ) ^ (l + 1)) • (x ^ 2 • Ω) ^ (l + 1) := by
      rw [Matrix.mul_neg, Matrix.smul_mul, ← pow_succ, ← neg_smul]; congr 1; ring
    rw [hstep]

private lemma oscBlock_pow_odd (x : ℝ) (Ω : Matrix n n ℝ) (l : ℕ) :
    (x • Matrix.fromBlocks (0 : Matrix n n ℝ) 1 (-Ω) 0) ^ (2 * l + 1) =
      Matrix.fromBlocks 0 ((x * (-1 : ℝ) ^ l) • (x ^ 2 • Ω) ^ l)
        (-((x * (-1 : ℝ) ^ l) • (Ω * (x ^ 2 • Ω) ^ l))) 0 := by
  rw [pow_succ, oscBlock_pow_even, Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_zero, neg_zero,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_neg, smul_smul]
  rw [(((Commute.refl Ω).smul_left (x ^ 2)).pow_left l).eq, smul_neg, smul_smul]

/-- Harmonic oscillatory `2 × 2` block exponential in terms of `oscPhi0` and `oscPhi1`. -/
theorem exp_fromBlocks_oscillatory (x : ℝ) (Ω : Matrix n n ℝ) :
    NormedSpace.exp (x • Matrix.fromBlocks (0 : Matrix n n ℝ) 1 (-Ω) 0) =
      Matrix.fromBlocks (oscPhi0 (x ^ 2 • Ω)) (x • oscPhi1 (x ^ 2 • Ω))
        (-(x • (Ω * oscPhi1 (x ^ 2 • Ω)))) (oscPhi0 (x ^ 2 • Ω)) := by
  set M := x • Matrix.fromBlocks (0 : Matrix n n ℝ) (1 : Matrix n n ℝ) (-Ω) 0
  have hdiag : ∀ (c : n → n ⊕ n) (i j : n),
      (∀ l, (M ^ (2 * l)) (c i) (c j) = (((-1 : ℝ) ^ l) • (x ^ 2 • Ω) ^ l) i j) →
      (∀ l, (M ^ (2 * l + 1)) (c i) (c j) = 0) →
      NormedSpace.exp M (c i) (c j) = oscPhi0 (x ^ 2 • Ω) i j := fun c i j he ho ↦ by
    have heven : HasSum (fun l : ℕ ↦ (((2 * l).factorial : ℝ)⁻¹) * (M ^ (2 * l)) (c i) (c j))
        (oscPhi0 (x ^ 2 • Ω) i j) :=
      (hasSum_entry_of_hasSum_matrix (hasSum_oscPhi0 (x ^ 2 • Ω)) i j).congr_fun fun l ↦ by
        simp only [he l, Matrix.smul_apply, smul_eq_mul]; ring
    simpa [add_zero] using (exp_apply_hasSum_real M (c i) (c j)).unique
      (heven.even_add_odd (show HasSum (fun l : ℕ ↦ (((2 * l + 1).factorial : ℝ)⁻¹) *
        (M ^ (2 * l + 1)) (c i) (c j)) 0 by simp [ho]))
  ext (i | i) (j | j)
  · exact hdiag Sum.inl i j (fun _ ↦ by simp [M, oscBlock_pow_even])
      (fun _ ↦ by simp [M, oscBlock_pow_odd])
  · have hodd : HasSum (fun l : ℕ ↦ (((2 * l + 1).factorial : ℝ)⁻¹) *
        (M ^ (2 * l + 1)) (Sum.inl i) (Sum.inr j)) ((x • oscPhi1 (x ^ 2 • Ω)) i j) :=
      ((hasSum_entry_of_hasSum_matrix (hasSum_oscPhi1 (x ^ 2 • Ω)) i j).mul_left x).congr_fun
        fun l ↦ by simp only [M, oscBlock_pow_odd, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
          smul_eq_mul]; ring
    simpa [zero_add] using (exp_apply_hasSum_real M (Sum.inl i) (Sum.inr j)).unique
      ((show HasSum (fun l : ℕ ↦ (((2 * l).factorial : ℝ)⁻¹) *
        (M ^ (2 * l)) (Sum.inl i) (Sum.inr j)) 0 by simp [M, oscBlock_pow_even]).even_add_odd hodd)
  · let f : Matrix n n ℝ →+ ℝ :=
      { toFun := fun A ↦ (-(x • (Ω * A))) i j, map_zero' := by simp,
        map_add' := fun A B ↦ by simp [Matrix.mul_add, smul_add]; ring }
    have hodd : HasSum (fun l : ℕ ↦ (((2 * l + 1).factorial : ℝ)⁻¹) *
        (M ^ (2 * l + 1)) (Sum.inr i) (Sum.inl j)) ((-(x • (Ω * oscPhi1 (x ^ 2 • Ω)))) i j) :=
      ((hasSum_oscPhi1 (x ^ 2 • Ω)).map f ((continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (continuous_id.matrix_elem k j)).const_mul x).neg).congr_fun
        fun l ↦ by
          simp only [Function.comp_apply, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, M,
            oscBlock_pow_odd, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.smul_apply,
            Matrix.mul_smul, smul_eq_mul]; ring
    simpa [zero_add] using (exp_apply_hasSum_real M (Sum.inr i) (Sum.inl j)).unique
      ((show HasSum (fun l : ℕ ↦ (((2 * l).factorial : ℝ)⁻¹) *
        (M ^ (2 * l)) (Sum.inr i) (Sum.inl j)) 0 by simp [M, oscBlock_pow_even]).even_add_odd hodd)
  · exact hdiag Sum.inr i j (fun _ ↦ by simp [M, oscBlock_pow_even])
      (fun _ ↦ by simp [M, oscBlock_pow_odd])

end OscillatoryBlockExp

section DampedOscillatoryBlockExp
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix hyperbolic cosine $\cosh(X) = \frac{1}{2}(\exp(X) + \exp(-X))$. -/
noncomputable def matrixCosh (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (NormedSpace.exp X + NormedSpace.exp (-X))

theorem matrixCosh_def (X : Matrix n n ℝ) :
    matrixCosh X = (1 / 2 : ℝ) • (NormedSpace.exp X + NormedSpace.exp (-X)) := rfl

/-- Matrix hyperbolic sine $\sinh(X) = \frac{1}{2}(\exp(X) - \exp(-X))$. -/
noncomputable def matrixSinh (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (NormedSpace.exp X - NormedSpace.exp (-X))

theorem matrixSinh_def (X : Matrix n n ℝ) :
    matrixSinh X = (1 / 2 : ℝ) • (NormedSpace.exp X - NormedSpace.exp (-X)) := rfl

@[simp] theorem matrixCosh_zero : matrixCosh (0 : Matrix n n ℝ) = 1 := by
  simp only [matrixCosh_def, neg_zero, NormedSpace.exp_zero, ← two_smul ℝ, smul_smul]; norm_num

@[simp] theorem matrixSinh_zero : matrixSinh (0 : Matrix n n ℝ) = 0 := by simp [matrixSinh_def]

/-- `(1, 1)` block of the damped-oscillatory block exponential. -/
noncomputable def dampedOscBlock11 (h : ℝ) (N Γ : Matrix n n ℝ) : Matrix n n ℝ :=
  NormedSpace.exp ((h / 2) • N) * (matrixCosh ((h / 2) • Γ) - N * matrixSinh ((h / 2) • Γ) * Γ⁻¹)

theorem dampedOscBlock11_def (h : ℝ) (N Γ : Matrix n n ℝ) :
    dampedOscBlock11 h N Γ = NormedSpace.exp ((h / 2) • N) *
      (matrixCosh ((h / 2) • Γ) - N * matrixSinh ((h / 2) • Γ) * Γ⁻¹) := rfl

/-- `(1, 2)` block of the damped-oscillatory block exponential. -/
noncomputable def dampedOscBlock12 (h : ℝ) (N Γ : Matrix n n ℝ) : Matrix n n ℝ :=
  (2 : ℝ) • (NormedSpace.exp ((h / 2) • N) * matrixSinh ((h / 2) • Γ) * Γ⁻¹)

theorem dampedOscBlock12_def (h : ℝ) (N Γ : Matrix n n ℝ) :
    dampedOscBlock12 h N Γ =
      (2 : ℝ) • (NormedSpace.exp ((h / 2) • N) * matrixSinh ((h / 2) • Γ) * Γ⁻¹) := rfl

/-- `(2, 1)` block of the damped-oscillatory block exponential: $-\Omega E_{12}$. -/
noncomputable def dampedOscBlock21 (h : ℝ) (N Ω Γ : Matrix n n ℝ) : Matrix n n ℝ :=
  -(Ω * dampedOscBlock12 h N Γ)

theorem dampedOscBlock21_def (h : ℝ) (N Ω Γ : Matrix n n ℝ) :
    dampedOscBlock21 h N Ω Γ = -(Ω * dampedOscBlock12 h N Γ) := rfl

/-- `(2, 2)` block of the damped-oscillatory block exponential. -/
noncomputable def dampedOscBlock22 (h : ℝ) (N Γ : Matrix n n ℝ) : Matrix n n ℝ :=
  NormedSpace.exp ((h / 2) • N) * (matrixCosh ((h / 2) • Γ) + N * matrixSinh ((h / 2) • Γ) * Γ⁻¹)

theorem dampedOscBlock22_def (h : ℝ) (N Γ : Matrix n n ℝ) :
    dampedOscBlock22 h N Γ = NormedSpace.exp ((h / 2) • N) *
      (matrixCosh ((h / 2) • Γ) + N * matrixSinh ((h / 2) • Γ) * Γ⁻¹) := rfl

private lemma commute_inv_right {A B : Matrix n n ℝ} (hB : IsUnit B.det) (h : Commute A B) :
    Commute A B⁻¹ := by
  rw [Commute, SemiconjBy]
  calc A * B⁻¹ = B⁻¹ * B * (A * B⁻¹) := by rw [Matrix.nonsing_inv_mul B hB, Matrix.one_mul]
    _ = B⁻¹ * (A * B) * B⁻¹ := by simp only [Matrix.mul_assoc, h.eq]
    _ = B⁻¹ * A := by simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB, Matrix.mul_one]

private lemma dampedOsc_diag_conj {N Ω Γ : Matrix n n ℝ}
    (hΓ : IsUnit Γ.det) (hsq : Γ ^ 2 = N ^ 2 - (4 : ℝ) • Ω) (hcomm : Commute N Γ) :
    let Lp := (1 / 2 : ℝ) • (N + Γ); let Lm := (1 / 2 : ℝ) • (N - Γ)
    let P := Matrix.fromBlocks (1 : Matrix n n ℝ) 1 Lp Lm
    let Q := Matrix.fromBlocks (-(Γ⁻¹ * Lm)) Γ⁻¹ (Γ⁻¹ * Lp) (-Γ⁻¹)
    IsUnit P.det ∧ P⁻¹ = Q ∧ Lp * Lm = Ω ∧ Commute Lp Lm ∧
      Matrix.fromBlocks (0 : Matrix n n ℝ) 1 (-Ω) N = P * Matrix.fromBlocks Lp 0 0 Lm * P⁻¹ := by
  intro Lp Lm P Q
  have hΓl : Γ⁻¹ * Γ = 1 := Matrix.nonsing_inv_mul Γ hΓ
  have hΓr : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv Γ hΓ
  have hN_inv := commute_inv_right hΓ hcomm
  have hΓ_inv := commute_inv_right hΓ (Commute.refl Γ)
  have hLp_add : Lp + Lm = N := by
    simp only [Lp, Lm, ← smul_add, add_add_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
  have hLp_sub : Lp - Lm = Γ := by
    simp only [Lp, Lm, ← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
  have hLp_mul : Lp * Lm = Ω := by
    have hprod : (N + Γ) * (N - Γ) = (4 : ℝ) • Ω := by
      rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, ← sq, ← sq, hcomm.eq, hsq]; abel
    simp only [Lp, Lm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod]; norm_num
  have hLpLm : Commute Lp Lm :=
    (((Commute.refl N).add_left hcomm.symm).smul_left _).sub_right
      ((hcomm.add_left (Commute.refl Γ)).smul_left _) |>.smul_right _
  have hPQ : P * Q = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; congr 1
    · rw [Matrix.one_mul, Matrix.one_mul, neg_add_eq_sub, ← Matrix.mul_sub, hLp_sub, hΓl]
    · simp
    · rw [Matrix.mul_neg, neg_add_eq_zero, ← Matrix.mul_assoc,
        ((hN_inv.add_left hΓ_inv).smul_left (1 / 2 : ℝ)).eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc Lm, ((hN_inv.sub_left hΓ_inv).smul_left (1 / 2 : ℝ)).eq,
        Matrix.mul_assoc, hLpLm.eq]
    · rw [Matrix.mul_neg, ← sub_eq_add_neg, ← Matrix.sub_mul, hLp_sub, hΓr]
  have hQP : Q * P = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; congr 1
    · rw [Matrix.mul_one, neg_add_eq_sub, ← Matrix.mul_sub, hLp_sub, hΓl]
    · simp
    · rw [Matrix.mul_one, Matrix.neg_mul, add_neg_cancel]
    · rw [Matrix.mul_one, Matrix.neg_mul, ← sub_eq_add_neg, ← Matrix.mul_sub, hLp_sub, hΓl]
  have hP_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hKP : Matrix.fromBlocks (0 : Matrix n n ℝ) 1 (-Ω) N * P =
      P * Matrix.fromBlocks Lp 0 0 Lm := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; congr 1 <;> simp
    · simp only [← hLp_mul, ← hLp_add, Matrix.add_mul, hLpLm.eq]; abel
    · simp only [← hLp_mul, ← hLp_add, Matrix.add_mul]; abel
  refine ⟨hP_unit, Matrix.inv_eq_right_inv hPQ, hLp_mul, hLpLm, ?_⟩
  rw [← hKP, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.mul_one]

/-- Damped-oscillatory `2 × 2` block exponential for invertible `Γ` with `Γ ^ 2 = N ^ 2 - 4 • Ω`
and `Commute N Γ`. -/
theorem exp_fromBlocks_damped_oscillatory (h : ℝ) {N Ω Γ : Matrix n n ℝ}
    (hΓ : IsUnit Γ.det) (hsq : Γ ^ 2 = N ^ 2 - (4 : ℝ) • Ω) (hcomm : Commute N Γ) :
    NormedSpace.exp (h • Matrix.fromBlocks (0 : Matrix n n ℝ) 1 (-Ω) N) =
      Matrix.fromBlocks (dampedOscBlock11 h N Γ) (dampedOscBlock12 h N Γ)
        (dampedOscBlock21 h N Ω Γ) (dampedOscBlock22 h N Γ) := by
  let Lp : Matrix n n ℝ := (1 / 2 : ℝ) • (N + Γ); let Lm : Matrix n n ℝ := (1 / 2 : ℝ) • (N - Γ)
  obtain ⟨hP_unit, hP_inv, hLp_mul, hLpLm, hK_conj⟩ := dampedOsc_diag_conj hΓ hsq hcomm
  rw [hK_conj, ← Matrix.mul_exp_smul_mul_inv hP_unit h, Matrix.fromBlocks_smul, smul_zero,
    Matrix.exp_fromBlocks_diagonal, hP_inv]
  have hΓl : Γ⁻¹ * Γ = 1 := Matrix.nonsing_inv_mul Γ hΓ
  have hΓr : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv Γ hΓ
  have hN_inv := commute_inv_right hΓ hcomm
  have hΓ_inv := commute_inv_right hΓ (Commute.refl Γ)
  set A := NormedSpace.exp (h • Lp); set B := NormedSpace.exp (h • Lm)
  set E_N := NormedSpace.exp ((h / 2) • N)
  have hA_eq : A = E_N * NormedSpace.exp ((h / 2) • Γ) := by
    dsimp only [A]; rw [show h • Lp = (h / 2) • N + (h / 2) • Γ by
      dsimp only [Lp]; rw [smul_smul, smul_add, show h * (1 / 2) = h / 2 by ring]]
    exact Matrix.exp_add_of_commute _ _ ((hcomm.smul_left (h / 2)).smul_right (h / 2))
  have hB_eq : B = E_N * NormedSpace.exp (-((h / 2) • Γ)) := by
    dsimp only [B]; rw [show h • Lm = (h / 2) • N + -((h / 2) • Γ) by
      dsimp only [Lm]; rw [smul_smul, smul_sub, sub_eq_add_neg, show h * (1 / 2) = h / 2 by ring]]
    exact Matrix.exp_add_of_commute _ _ (((hcomm.smul_left (h / 2)).smul_right (h / 2)).neg_right)
  have hsum : A + B = (2 : ℝ) • (E_N * matrixCosh ((h / 2) • Γ)) := by
    rw [hA_eq, hB_eq, matrixCosh_def, Matrix.mul_smul, smul_smul, Matrix.mul_add]; norm_num
  have hdiff : A - B = (2 : ℝ) • (E_N * matrixSinh ((h / 2) • Γ)) := by
    rw [hA_eq, hB_eq, matrixSinh_def, Matrix.mul_smul, smul_smul, Matrix.mul_sub]; norm_num
  have hdiag_norm : (1 / 2 : ℝ) • (A + B) = E_N * matrixCosh ((h / 2) • Γ) ∧
      (1 / 2 : ℝ) • (N * (A - B) * Γ⁻¹) = E_N * (N * matrixSinh ((h / 2) • Γ) * Γ⁻¹) := by
    refine ⟨by rw [hsum, smul_smul]; norm_num, ?_⟩
    rw [hdiff, Matrix.mul_smul, Matrix.smul_mul, smul_smul]; norm_num
    rw [← Matrix.mul_assoc N E_N, ← (((Commute.refl N).smul_left (h / 2)).exp_left).eq,
      Matrix.mul_assoc E_N N, Matrix.mul_assoc E_N]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add]; congr 1
  · have hL1 : A * (Γ⁻¹ * Lm) = (1 / 2 : ℝ) • (N * A * Γ⁻¹ - A) := by
      simp only [Lm, Matrix.mul_smul, Matrix.mul_sub]
      rw [← hN_inv.eq, ← Matrix.mul_assoc,
        ((((Commute.refl N).add_left hcomm.symm).smul_left (1 / 2 : ℝ)).smul_left h).exp_left.eq,
        hΓl, Matrix.mul_one]
    have hL2 : B * (Γ⁻¹ * Lp) = (1 / 2 : ℝ) • (N * B * Γ⁻¹ + B) := by
      simp only [Lp, Matrix.mul_smul, Matrix.mul_add]
      rw [← hN_inv.eq, ← Matrix.mul_assoc,
        ((((Commute.refl N).sub_left hcomm.symm).smul_left (1 / 2 : ℝ)).smul_left h).exp_left.eq,
        hΓl, Matrix.mul_one]
    rw [dampedOscBlock11_def, Matrix.mul_sub, ← hdiag_norm.1, ← hdiag_norm.2, Matrix.mul_neg, hL1,
      hL2, Matrix.mul_sub, Matrix.sub_mul, ← smul_neg, ← smul_add, ← smul_sub]; congr 1; abel
  · rw [dampedOscBlock12_def, Matrix.mul_neg, ← sub_eq_add_neg, ← Matrix.sub_mul, hdiff,
      Matrix.smul_mul]
  · have hA_Ω : Lp * A * (Γ⁻¹ * Lm) = Ω * (A * Γ⁻¹) := by
      rw [← ((hN_inv.sub_left hΓ_inv).smul_left (1 / 2 : ℝ)).eq, ← Matrix.mul_assoc,
        Matrix.mul_assoc Lp, ((hLpLm.smul_left h).exp_left).eq, ← Matrix.mul_assoc Lp, hLp_mul,
        Matrix.mul_assoc]
    have hB_Ω : Lm * B * (Γ⁻¹ * Lp) = Ω * (B * Γ⁻¹) := by
      rw [← ((hN_inv.add_left hΓ_inv).smul_left (1 / 2 : ℝ)).eq, ← Matrix.mul_assoc,
        Matrix.mul_assoc Lm, ((hLpLm.symm.smul_left h).exp_left).eq, ← Matrix.mul_assoc Lm,
        hLpLm.symm.eq, hLp_mul, Matrix.mul_assoc]
    rw [dampedOscBlock21_def, dampedOscBlock12_def, Matrix.mul_neg, hA_Ω, hB_Ω, neg_add_eq_sub,
      ← Matrix.mul_sub, ← Matrix.sub_mul, ← neg_sub A B, Matrix.neg_mul, Matrix.mul_neg, hdiff,
      Matrix.smul_mul, Matrix.mul_smul]
  · have hR1 : Lp * A * Γ⁻¹ = (1 / 2 : ℝ) • (N * A * Γ⁻¹ + A) := by
      simp only [Lp, Matrix.smul_mul, Matrix.add_mul]
      rw [← (((hcomm.add_left (Commute.refl Γ)).smul_left (1 / 2 : ℝ)).smul_left h).exp_left.eq,
        Matrix.mul_assoc A, hΓr, Matrix.mul_one]
    have hR2 : Lm * B * Γ⁻¹ = (1 / 2 : ℝ) • (N * B * Γ⁻¹ - B) := by
      simp only [Lm, Matrix.smul_mul, Matrix.sub_mul]
      rw [← (((hcomm.sub_left (Commute.refl Γ)).smul_left (1 / 2 : ℝ)).smul_left h).exp_left.eq,
        Matrix.mul_assoc B, hΓr, Matrix.mul_one]
    rw [dampedOscBlock22_def, Matrix.mul_add, ← hdiag_norm.1, ← hdiag_norm.2, Matrix.mul_neg, hR1,
      hR2, Matrix.mul_sub, Matrix.sub_mul, ← smul_neg, ← smul_add, ← smul_add]; congr 1; abel

end DampedOscillatoryBlockExp

/-! ### 4. Concrete Nontrivial `Fin 2` Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness for `oscPhi0` and `oscPhi1` on a nonzero nilpotent `2 × 2` matrix. -/
theorem exists_oscPhi_fin_two_witness :
    ∃ V : Matrix (Fin 2) (Fin 2) ℝ, V ≠ 0 ∧ oscPhi0 V = 1 - (1 / 2 : ℝ) • V ∧
      oscPhi1 V = 1 - (1 / 6 : ℝ) • V ∧ oscPhi0 V ≠ oscPhi1 V := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hV_ne : V ≠ 0 := fun h ↦ by have h01 := congrFun (congrFun h 0) 1; simp [V] at h01
  have hV2 : V ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply]
  have hVpow : ∀ l : ℕ, V ^ (l + 2) = 0 := fun l ↦ by rw [pow_add, hV2, Matrix.mul_zero]
  have hval (m : ℕ) :
      (∑' l : ℕ, (((-1 : ℝ) ^ l) / ((2 * l + m).factorial : ℝ)) • V ^ l) =
        (1 / (m.factorial : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (1 / ((2 + m).factorial : ℝ)) • V := by
    rw [← (summable_oscPhi_term m V).sum_add_tsum_nat_add 2,
      show (∑' l : ℕ, (((-1 : ℝ) ^ (l + 2)) / ((2 * (l + 2) + m).factorial : ℝ)) •
        V ^ (l + 2)) = 0 by simp [hVpow], add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.mul_zero, zero_add, pow_zero, pow_one, Nat.mul_one, neg_div, neg_smul,
      sub_eq_add_neg]
  have h0 : oscPhi0 V = 1 - (1 / 2 : ℝ) • V := by
    simpa [oscPhi0_def, Nat.factorial_zero, Nat.factorial_two] using hval 0
  have h1 : oscPhi1 V = 1 - (1 / 6 : ℝ) • V := by
    simpa [oscPhi1_def, Nat.factorial_one, show (2 + 1).factorial = 6 by decide] using hval 1
  refine ⟨V, hV_ne, h0, h1, fun heq ↦ ?_⟩
  rw [h0, h1] at heq; have h01 := congrFun (congrFun heq 0) 1; simp [V] at h01

/-- Concrete `Fin 2` non-vacuity witness for `exp_fromBlocks_damped_oscillatory`. -/
theorem exists_dampedOsc_fin_two_witness :
    ∃ N Ω Γ : Matrix (Fin 2) (Fin 2) ℝ,
      Ω ≠ 0 ∧ IsUnit Γ.det ∧ Γ ^ 2 = N ^ 2 - (4 : ℝ) • Ω ∧ Commute N Γ ∧
      ∀ h : ℝ, NormedSpace.exp (h • Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-Ω) N) =
        Matrix.fromBlocks (dampedOscBlock11 h N Γ) (dampedOscBlock12 h N Γ)
          (dampedOscBlock21 h N Ω Γ) (dampedOscBlock22 h N Γ) := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hΩ : Ω ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [Ω] at h00
  have hΓ : IsUnit Γ.det := by
    simp only [Γ, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]; norm_num
  have hsq : Γ ^ 2 = N ^ 2 - (4 : ℝ) • Ω := by
    simp only [Γ, N, Ω, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.zero_mul,
      smul_smul, smul_neg, zero_sub, neg_neg]; norm_num
  exact ⟨N, Ω, Γ, hΩ, hΓ, hsq, Commute.zero_left Γ,
    fun h ↦ exp_fromBlocks_damped_oscillatory h hΓ hsq (Commute.zero_left Γ)⟩

end Witnesses

end NumericalAnalysis
