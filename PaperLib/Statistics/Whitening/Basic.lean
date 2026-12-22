module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic

/-!
# Whitening Matrices, Variance–Correlation Decomposition, and Cross-Moments

Foundational definitions and algebraic identities for whitening (sphering) transformations of a
positive-definite covariance matrix $\Sigma \in \mathbb{R}^{\iota \times \iota}$.

## Main declarations

- `Matrix.IsWhiteningMatrix`: predicate `W * Σ * Wᵀ = 1` characterizing matrices `W` that sphere a
  covariance matrix `Σ` to the identity covariance, together with the precision Gram equivalence
  `IsWhiteningMatrix Σ W ↔ Wᵀ * W = Σ⁻¹` for positive-definite `Σ`.
- `Matrix.varDiag`, `Matrix.varDiagSqrt`, `Matrix.varDiagInvSqrt`: the diagonal variance matrix
  $V = \mathrm{diag}(\Sigma_{ii})$, its positive square root $V^{1/2}$, and its inverse square root
  $V^{-1/2}$.
- `Matrix.covSqrt` and `Matrix.posDefInvSqrt`: the unique positive-semidefinite symmetric matrix
  square root $\Sigma^{1/2}$ and positive-definite inverse square root $\Sigma^{-1/2}$.
- `Matrix.covToCorr`: the correlation matrix $P = V^{-1/2} \Sigma V^{-1/2}$, proved positive
  definite, standardized (`Matrix.IsStandardized`), in `Matrix.elliptope` on `Fin d`, and
  satisfying the reconstruction identity $V^{1/2} P V^{1/2} = \Sigma$.
- `Matrix.whitenCrossCov` and `Matrix.whitenCrossCorr`: the cross-covariance matrix
  $\Phi = W \Sigma$ and cross-correlation matrix $\Psi = W \Sigma V^{-1/2}$ between whitened and
  original coordinates, together with the squared multiple-correlation column-sum identity
  column-sum identity $\Psi^T \Psi = P$ and $\sum_i \Psi_{ij}^2 = 1$.
-/

public section

open scoped Matrix MatrixOrder

namespace Matrix

/-! ### Whitening predicate and precision-matrix characterization -/

/-- A square real matrix `W` is a *whitening* (or *sphering*) matrix for a covariance matrix `S`
if `W * S * Wᵀ = 1`. -/
@[expose] def IsWhiteningMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (S W : Matrix ι ι ℝ) :
    Prop :=
  W * S * Wᵀ = 1

theorem isWhiteningMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S W : Matrix ι ι ℝ) :
    IsWhiteningMatrix S W ↔ W * S * Wᵀ = 1 :=
  Iff.rfl

/-- Unfolding equivalence `IsWhiteningMatrix S W ↔ W * S * Wᵀ = 1`. -/
@[simp, grind =]
theorem isWhiteningMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S W : Matrix ι ι ℝ} :
    IsWhiteningMatrix S W ↔ W * S * Wᵀ = 1 :=
  Iff.rfl

/-- Every whitening matrix `W` satisfying `W * S * Wᵀ = 1` is invertible (`IsUnit W`). -/
theorem IsWhiteningMatrix.isUnit_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S W : Matrix ι ι ℝ} (hW : IsWhiteningMatrix S W) :
    IsUnit W := by
  rw [isUnit_iff_isUnit_det]
  have hdet : W.det * (S.det * W.det) = 1 := by
    simpa [det_mul, det_transpose, mul_assoc] using congrArg Matrix.det hW
  exact IsUnit.of_mul_eq_one (S.det * W.det) hdet

/-- For a positive-definite covariance matrix `S`, a matrix `W` satisfies the whitening condition
`W * S * Wᵀ = 1` if and only if it factors the precision matrix as `Wᵀ * W = S⁻¹`. -/
theorem PosDef.isWhiteningMatrix_iff_transpose_mul_self_eq_inv
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S W : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsWhiteningMatrix S W ↔ Wᵀ * W = S⁻¹ := by
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  constructor
  · intro hW
    have hWdet : IsUnit W.det := (isUnit_iff_isUnit_det W).mp hW.isUnit_left
    have h1 : S * (Wᵀ * W) = 1 := by
      calc S * (Wᵀ * W)
        _ = (W⁻¹ * W) * S * (Wᵀ * W) := by rw [nonsing_inv_mul _ hWdet, one_mul]
        _ = W⁻¹ * (W * S * Wᵀ) * W := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hW, mul_one, nonsing_inv_mul _ hWdet]
    calc Wᵀ * W
      _ = (S⁻¹ * S) * (Wᵀ * W) := by rw [nonsing_inv_mul _ hSdet, one_mul]
      _ = S⁻¹ * (S * (Wᵀ * W)) := by simp [Matrix.mul_assoc]
      _ = S⁻¹ := by rw [h1, mul_one]
  · intro hWtW
    have hWdet : IsUnit W.det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have hdet : W.det * W.det = (S⁻¹).det := by
        simpa [det_mul, det_transpose] using congrArg Matrix.det hWtW
      rw [h0, zero_mul] at hdet
      exact hS.inv.det_pos.ne' hdet.symm
    have hWt_det : IsUnit Wᵀ.det := by simpa [det_transpose] using hWdet
    have h1 : (Wᵀ * W) * S = 1 := by rw [hWtW, nonsing_inv_mul _ hSdet]
    have hWS : W * S = (Wᵀ)⁻¹ := by
      calc W * S
        _ = ((Wᵀ)⁻¹ * Wᵀ) * (W * S) := by rw [nonsing_inv_mul _ hWt_det, one_mul]
        _ = (Wᵀ)⁻¹ * ((Wᵀ * W) * S) := by simp [Matrix.mul_assoc]
        _ = (Wᵀ)⁻¹ := by rw [h1, mul_one]
    rw [IsWhiteningMatrix, hWS, nonsing_inv_mul _ hWt_det]

/-! ### Diagonal variance matrices and square roots -/

/-- The diagonal variance matrix `V = diag(S₁₁, …, S_dd)` extracted from `S`. -/
@[expose] def varDiag {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal S.diag

theorem varDiag_def {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) :
    varDiag S = Matrix.diagonal S.diag :=
  rfl

@[simp, grind =]
theorem varDiag_apply_same {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) (i : ι) :
    varDiag S i i = S i i := by
  simp [varDiag]

@[simp, grind =]
theorem varDiag_apply_of_ne {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) {i j : ι}
    (h : i ≠ j) :
    varDiag S i j = 0 := by
  simp [varDiag, h]

/-- The diagonal variance matrix `varDiag S` is symmetric. -/
theorem isSymm_varDiag {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) : (varDiag S).IsSymm :=
  isSymm_diagonal _

@[simp, grind =]
theorem trace_varDiag {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    (varDiag S).trace = S.trace := by
  simp [varDiag, Matrix.trace]

/-- The diagonal standard-deviation matrix `V^{1/2} = diag(√S₁₁, …, √S_dd)`. -/
@[expose] noncomputable def varDiagSqrt {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (S i i)

theorem varDiagSqrt_def {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) :
    varDiagSqrt S = Matrix.diagonal fun i ↦ Real.sqrt (S i i) :=
  rfl

@[simp, grind =]
theorem varDiagSqrt_apply_same {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) (i : ι) :
    varDiagSqrt S i i = Real.sqrt (S i i) := by
  simp [varDiagSqrt]

@[simp, grind =]
theorem varDiagSqrt_apply_of_ne {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) {i j : ι}
    (h : i ≠ j) :
    varDiagSqrt S i j = 0 := by
  simp [varDiagSqrt, h]

/-- The diagonal standard-deviation matrix `varDiagSqrt S` is symmetric. -/
theorem isSymm_varDiagSqrt {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) :
    (varDiagSqrt S).IsSymm :=
  isSymm_diagonal _

/-- The inverse diagonal standard-deviation matrix `V^{-1/2} = diag((√S₁₁)⁻¹, …, (√S_dd)⁻¹)`. -/
@[expose] noncomputable def varDiagInvSqrt {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (S i i))⁻¹

theorem varDiagInvSqrt_def {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) :
    varDiagInvSqrt S = Matrix.diagonal fun i ↦ (Real.sqrt (S i i))⁻¹ :=
  rfl

@[simp, grind =]
theorem varDiagInvSqrt_apply_same {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) (i : ι) :
    varDiagInvSqrt S i i = (Real.sqrt (S i i))⁻¹ := by
  simp [varDiagInvSqrt]

@[simp, grind =]
theorem varDiagInvSqrt_apply_of_ne {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) {i j : ι}
    (h : i ≠ j) :
    varDiagInvSqrt S i j = 0 := by
  simp [varDiagInvSqrt, h]

/-- The inverse diagonal standard-deviation matrix `varDiagInvSqrt S` is symmetric. -/
theorem isSymm_varDiagInvSqrt {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) :
    (varDiagInvSqrt S).IsSymm :=
  isSymm_diagonal _

/-- For positive-semidefinite `S`, `varDiagSqrt S * varDiagSqrt S = varDiag S`. -/
theorem PosSemidef.varDiagSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    varDiagSqrt S * varDiagSqrt S = varDiag S := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hnn : 0 ≤ S i i := by simpa using hS.diag_nonneg
    simp [varDiagSqrt, varDiag, Real.mul_self_sqrt hnn]
  · simp [varDiagSqrt, varDiag, hij]

/-- For positive-definite `S`, the diagonal variance matrix `varDiag S` is positive definite. -/
theorem PosDef.posDef_varDiag {ι : Type*} [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : (varDiag S).PosDef := by
  rw [varDiag]
  exact PosDef.diagonal (n := ι) fun i ↦ by simpa using hS.diag_pos (i := i)

/-- For positive-definite `S`, `varDiagSqrt S` is positive definite. -/
theorem PosDef.posDef_varDiagSqrt {ι : Type*} [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : (varDiagSqrt S).PosDef := by
  rw [varDiagSqrt]
  exact PosDef.diagonal (n := ι) fun i ↦ Real.sqrt_pos.mpr (hS.diag_pos (i := i))

/-- For positive-definite `S`, `varDiagInvSqrt S` is positive definite. -/
theorem PosDef.posDef_varDiagInvSqrt {ι : Type*} [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : (varDiagInvSqrt S).PosDef := by
  rw [varDiagInvSqrt]
  exact PosDef.diagonal (n := ι) fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hS.diag_pos (i := i)))

@[simp, grind =]
theorem PosDef.varDiagSqrt_mul_varDiagInvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    varDiagSqrt S * varDiagInvSqrt S = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hne : Real.sqrt (S i i) ≠ 0 := (Real.sqrt_pos.mpr hS.diag_pos).ne'
    simp [varDiagSqrt, varDiagInvSqrt, hne]
  · simp [varDiagSqrt, varDiagInvSqrt, hij]

@[simp, grind =]
theorem PosDef.varDiagInvSqrt_mul_varDiagSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    varDiagInvSqrt S * varDiagSqrt S = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hne : Real.sqrt (S i i) ≠ 0 := (Real.sqrt_pos.mpr hS.diag_pos).ne'
    simp [varDiagSqrt, varDiagInvSqrt, hne]
  · simp [varDiagSqrt, varDiagInvSqrt, hij]

/-- For positive-definite `S`, `varDiagInvSqrt S * varDiagInvSqrt S = (varDiag S)⁻¹`. -/
theorem PosDef.varDiagInvSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    varDiagInvSqrt S * varDiagInvSqrt S = (varDiag S)⁻¹ := by
  have h1 : varDiag S * (varDiagInvSqrt S * varDiagInvSqrt S) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < S i i := hS.diag_pos
      have hne : Real.sqrt (S i i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [varDiag, varDiagInvSqrt, diagonal_mul_diagonal, diagonal_apply_eq, diag_apply,
        one_apply_eq]
      have hsq : Real.sqrt (S i i) * Real.sqrt (S i i) = S i i := Real.mul_self_sqrt hpos.le
      calc S i i * ((Real.sqrt (S i i))⁻¹ * (Real.sqrt (S i i))⁻¹)
        _ = (Real.sqrt (S i i) * Real.sqrt (S i i)) *
              ((Real.sqrt (S i i))⁻¹ * (Real.sqrt (S i i))⁻¹) := by rw [hsq]
        _ = (Real.sqrt (S i i) * (Real.sqrt (S i i))⁻¹) *
              (Real.sqrt (S i i) * (Real.sqrt (S i i))⁻¹) := by ring
        _ = 1 := by simp [hne]
    · simp [varDiag, varDiagInvSqrt, hij]
  exact (inv_eq_right_inv h1).symm

@[simp, grind =]
theorem PosDef.inv_varDiagSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (varDiagSqrt S)⁻¹ = varDiagInvSqrt S :=
  inv_eq_right_inv hS.varDiagSqrt_mul_varDiagInvSqrt

/-! ### Positive-definite matrix square root and inverse square root -/

/-- The unique positive-semidefinite symmetric square root `S^{1/2}` of a real square matrix `S`
(defined via the continuous functional calculus without requiring a `DecidableEq ι` parameter). -/
@[expose] noncomputable def covSqrt {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  CFC.sqrt S

theorem covSqrt_def {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) :
    covSqrt S = (let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) :=
  rfl

/-- The symmetric matrix square root `covSqrt S` of any real matrix is positive semidefinite. -/
theorem posSemidef_covSqrt {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) :
    (covSqrt S).PosSemidef := by
  classical
  simpa [covSqrt] using nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)

/-- Over `ℝ`, `covSqrt S` is symmetric. -/
theorem isSymm_covSqrt {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) : (covSqrt S).IsSymm :=
  (posSemidef_covSqrt S).isHermitian

/-- For positive-semidefinite `S`, `covSqrt S * covSqrt S = S`. -/
theorem PosSemidef.covSqrt_mul_self {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    covSqrt S * covSqrt S = S := by
  classical
  change (let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) *
    (let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) = S
  let _ : DecidableEq ι := Classical.decEq ι
  exact CFC.sqrt_mul_sqrt_self S (nonneg_iff_posSemidef.mpr hS)

/-- Uniqueness of the positive-semidefinite matrix square root: for positive-semidefinite `S` and
`B`, `B = covSqrt S` holds if and only if `B * B = S`. -/
theorem PosSemidef.eq_covSqrt_iff {ι : Type*} [Fintype ι] {S B : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hB : B.PosSemidef) :
    B = covSqrt S ↔ B * B = S := by
  classical
  change B = (let _ : DecidableEq ι := Classical.decEq ι; CFC.sqrt S) ↔ B * B = S
  let _ : DecidableEq ι := Classical.decEq ι
  rw [eq_comm]
  exact CFC.sqrt_eq_iff S B (nonneg_iff_posSemidef.mpr hS) (nonneg_iff_posSemidef.mpr hB)

/-- For positive-definite `S`, the symmetric square root `covSqrt S` is positive definite. -/
theorem PosDef.posDef_covSqrt {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (covSqrt S).PosDef := by
  classical
  rw [(posSemidef_covSqrt S).posDef_iff_det_ne_zero]
  intro hdet
  have hsq := congrArg Matrix.det hS.posSemidef.covSqrt_mul_self
  rw [det_mul, hdet, zero_mul] at hsq
  exact hS.det_pos.ne' hsq.symm

/-- The inverse matrix square root `S^{-1/2} = (covSqrt S)⁻¹` of a matrix `S`. -/
@[expose] noncomputable def posDefInvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (covSqrt S)⁻¹

theorem posDefInvSqrt_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    posDefInvSqrt S = (covSqrt S)⁻¹ :=
  rfl

/-- For positive-semidefinite `S`, `posDefInvSqrt S` agrees with `covSqrt S⁻¹`. -/
theorem PosSemidef.posDefInvSqrt_eq_covSqrt_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    posDefInvSqrt S = covSqrt S⁻¹ := by
  have h1 : covSqrt S = CFC.sqrt S :=
    ((hS.eq_covSqrt_iff (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S))).mpr
      (CFC.sqrt_mul_sqrt_self S (nonneg_iff_posSemidef.mpr hS))).symm
  have h2 : covSqrt S⁻¹ = CFC.sqrt S⁻¹ :=
    ((hS.inv.eq_covSqrt_iff (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S⁻¹))).mpr
      (CFC.sqrt_mul_sqrt_self S⁻¹ (nonneg_iff_posSemidef.mpr hS.inv))).symm
  rw [posDefInvSqrt, h1, h2]
  exact hS.inv_sqrt

/-- For positive-definite `S`, the inverse square root `posDefInvSqrt S` is positive definite. -/
theorem PosDef.posDef_posDefInvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (posDefInvSqrt S).PosDef :=
  hS.posDef_covSqrt.inv

/-- For positive-definite `S`, `posDefInvSqrt S` is symmetric. -/
theorem PosDef.isSymm_posDefInvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (posDefInvSqrt S).IsSymm :=
  hS.posDef_posDefInvSqrt.isHermitian

@[simp, grind =]
theorem PosDef.covSqrt_mul_posDefInvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    covSqrt S * posDefInvSqrt S = 1 :=
  mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.posDef_covSqrt.det_pos.ne')

@[simp, grind =]
theorem PosDef.posDefInvSqrt_mul_covSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    posDefInvSqrt S * covSqrt S = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.posDef_covSqrt.det_pos.ne')

/-- For positive-definite `S`, `posDefInvSqrt S * posDefInvSqrt S = S⁻¹`. -/
theorem PosDef.posDefInvSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    posDefInvSqrt S * posDefInvSqrt S = S⁻¹ := by
  rw [hS.posSemidef.posDefInvSqrt_eq_covSqrt_inv]
  exact hS.inv.posSemidef.covSqrt_mul_self

/-- Uniqueness of the positive-semidefinite inverse matrix square root: for positive-definite `S`
and positive-semidefinite `B`, `B = posDefInvSqrt S` holds if and only if `B * B = S⁻¹`. -/
theorem PosDef.eq_posDefInvSqrt_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S B : Matrix ι ι ℝ} (hS : S.PosDef) (hB : B.PosSemidef) :
    B = posDefInvSqrt S ↔ B * B = S⁻¹ := by
  rw [hS.posSemidef.posDefInvSqrt_eq_covSqrt_inv]
  exact hS.inv.posSemidef.eq_covSqrt_iff hB

/-! ### Correlation matrix and variance–correlation decomposition -/

/-- The correlation matrix `P = V^{-1/2} S V^{-1/2}` associated to a covariance matrix `S`. -/
@[expose] noncomputable def covToCorr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  varDiagInvSqrt S * S * varDiagInvSqrt S

theorem covToCorr_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    covToCorr S = varDiagInvSqrt S * S * varDiagInvSqrt S :=
  rfl

@[simp, grind =]
theorem covToCorr_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (i j : ι) :
    covToCorr S i j = (Real.sqrt (S i i))⁻¹ * S i j * (Real.sqrt (S j j))⁻¹ := by
  simp [covToCorr, varDiagInvSqrt, mul_assoc]

/-- For positive-definite `S`, the correlation matrix `covToCorr S` is positive definite. -/
theorem PosDef.posDef_covToCorr {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : (covToCorr S).PosDef := by
  have hu : IsUnit (varDiagInvSqrt S) := hS.posDef_varDiagInvSqrt.isUnit
  have hform : covToCorr S = varDiagInvSqrt S * S * star (varDiagInvSqrt S) := by
    rw [covToCorr_def, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      (isSymm_varDiagInvSqrt S).eq]
  rw [hform]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu (x := S)).mpr hS

/-- For positive-definite `S`, the correlation matrix `covToCorr S` is symmetric. -/
theorem PosDef.isSymm_covToCorr {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : (covToCorr S).IsSymm :=
  hS.posDef_covToCorr.isHermitian

/-- For positive-definite `S`, `covToCorr S` has unit diagonal (`IsStandardized`). -/
theorem PosDef.isStandardized_covToCorr {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    (covToCorr S).IsStandardized := by
  intro i
  have hpos : 0 < S i i := hS.diag_pos
  have hne : Real.sqrt (S i i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [covToCorr_apply]
  calc (Real.sqrt (S i i))⁻¹ * S i i * (Real.sqrt (S i i))⁻¹
    _ = (Real.sqrt (S i i))⁻¹ * (Real.sqrt (S i i) * Real.sqrt (S i i)) *
          (Real.sqrt (S i i))⁻¹ := by rw [Real.mul_self_sqrt hpos.le]
    _ = ((Real.sqrt (S i i))⁻¹ * Real.sqrt (S i i)) *
          (Real.sqrt (S i i) * (Real.sqrt (S i i))⁻¹) := by ring
    _ = 1 := by simp [hne]

/-- Each diagonal entry of `covToCorr S` equals `1` when `S` is positive definite. -/
theorem PosDef.covToCorr_apply_same {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (i : ι) :
    covToCorr S i i = 1 :=
  hS.isStandardized_covToCorr i

/-- Every entry of the correlation matrix `covToCorr S` has absolute value at most `1` on any
finite index type `ι`. -/
theorem PosDef.abs_covToCorr_apply_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i j : ι) :
    |covToCorr S i j| ≤ 1 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmem : (covToCorr S).submatrix e e ∈ elliptope (Fintype.card ι) := by
    refine ⟨hS.posDef_covToCorr.posSemidef.submatrix e, fun k ↦ ?_⟩
    simpa [submatrix_apply] using hS.covToCorr_apply_same (e k)
  simpa [submatrix_apply, e] using abs_apply_le_one_of_mem_elliptope hmem (e.symm i) (e.symm j)

/-- Covariance reconstruction identity `S = V^{1/2} P V^{1/2}`. -/
theorem PosDef.varDiagSqrt_mul_covToCorr_mul_varDiagSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    varDiagSqrt S * covToCorr S * varDiagSqrt S = S := by
  calc varDiagSqrt S * (varDiagInvSqrt S * S * varDiagInvSqrt S) * varDiagSqrt S
    _ = (varDiagSqrt S * varDiagInvSqrt S) * S * (varDiagInvSqrt S * varDiagSqrt S) := by
      simp [Matrix.mul_assoc]
    _ = S := by simp [hS.varDiagSqrt_mul_varDiagInvSqrt, hS.varDiagInvSqrt_mul_varDiagSqrt]

/-- Inverse of the correlation matrix: `(covToCorr S)⁻¹ = varDiagSqrt S * S⁻¹ * varDiagSqrt S`. -/
theorem PosDef.inv_covToCorr {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    (covToCorr S)⁻¹ = varDiagSqrt S * S⁻¹ * varDiagSqrt S := by
  have h1 : covToCorr S * (varDiagSqrt S * S⁻¹ * varDiagSqrt S) = 1 := by
    calc (varDiagInvSqrt S * S * varDiagInvSqrt S) * (varDiagSqrt S * S⁻¹ * varDiagSqrt S)
      _ = varDiagInvSqrt S * (S * ((varDiagInvSqrt S * varDiagSqrt S) * S⁻¹)) * varDiagSqrt S := by
        simp [Matrix.mul_assoc]
      _ = 1 := by
        have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
        rw [hS.varDiagInvSqrt_mul_varDiagSqrt, one_mul, mul_nonsing_inv _ hSdet,
          mul_one, hS.varDiagInvSqrt_mul_varDiagSqrt]
  exact inv_eq_right_inv h1

/-! ### Cross-covariance, cross-correlation, and squared multiple correlation -/

/-- The cross-covariance matrix `Φ = W * S` between whitened variables `z = W x` and `x`. -/
@[expose] def whitenCrossCov {ι : Type*} [Fintype ι] (S W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  W * S

theorem whitenCrossCov_def {ι : Type*} [Fintype ι] (S W : Matrix ι ι ℝ) :
    whitenCrossCov S W = W * S :=
  rfl

@[simp, grind =]
theorem whitenCrossCov_apply {ι : Type*} [Fintype ι] (S W : Matrix ι ι ℝ) (i j : ι) :
    whitenCrossCov S W i j = ∑ k, W i k * S k j :=
  Matrix.mul_apply

/-- The cross-correlation matrix `Ψ = W * S * V^{-1/2}` between whitened variables `z = W x` and
original variables `x`. -/
@[expose] noncomputable def whitenCrossCorr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  W * S * varDiagInvSqrt S

theorem whitenCrossCorr_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S W : Matrix ι ι ℝ) :
    whitenCrossCorr S W = W * S * varDiagInvSqrt S :=
  rfl

/-- Factorization `whitenCrossCorr S W = whitenCrossCov S W * varDiagInvSqrt S`. -/
theorem whitenCrossCorr_eq_whitenCrossCov_mul_varDiagInvSqrt {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S W : Matrix ι ι ℝ) :
    whitenCrossCorr S W = whitenCrossCov S W * varDiagInvSqrt S :=
  rfl

@[simp, grind =]
theorem whitenCrossCorr_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (S W : Matrix ι ι ℝ)
    (i j : ι) :
    whitenCrossCorr S W i j = (∑ k, W i k * S k j) * (Real.sqrt (S j j))⁻¹ := by
  rw [whitenCrossCorr, varDiagInvSqrt, Matrix.mul_diagonal]
  simp [Matrix.mul_apply]

/-- For any whitening matrix `W` of a positive-definite covariance matrix `S`, the Gram matrix of
columns of the cross-covariance matrix `Φ = W * S` equals `S`: `Φᵀ * Φ = S`. -/
theorem PosDef.transpose_whitenCrossCov_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : IsWhiteningMatrix S W) :
    (whitenCrossCov S W)ᵀ * whitenCrossCov S W = S := by
  have hWtW : Wᵀ * W = S⁻¹ := (hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp hW
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  calc (whitenCrossCov S W)ᵀ * whitenCrossCov S W
    _ = S * (Wᵀ * W) * S := by
      have hSsym : Sᵀ = S := hS.isHermitian
      simp [whitenCrossCov_def, transpose_mul, hSsym, Matrix.mul_assoc]
    _ = S := by rw [hWtW, mul_nonsing_inv _ hSdet, one_mul]

/-- For any whitening matrix `W` of a positive-definite covariance matrix `S`, the Gram matrix of
columns of the cross-correlation matrix `Ψ` equals the correlation matrix `P`: `Ψᵀ * Ψ = P`. -/
theorem PosDef.transpose_whitenCrossCorr_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : IsWhiteningMatrix S W) :
    (whitenCrossCorr S W)ᵀ * whitenCrossCorr S W = covToCorr S := by
  have hWtW : Wᵀ * W = S⁻¹ := (hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp hW
  have hsym : Sᵀ = S := hS.isHermitian
  have hVsym : (varDiagInvSqrt S)ᵀ = varDiagInvSqrt S := isSymm_varDiagInvSqrt S
  calc (W * S * varDiagInvSqrt S)ᵀ * (W * S * varDiagInvSqrt S)
    _ = varDiagInvSqrt S * S * (Wᵀ * W) * S * varDiagInvSqrt S := by
      simp [transpose_mul, hsym, hVsym, Matrix.mul_assoc]
    _ = varDiagInvSqrt S * (S * S⁻¹) * S * varDiagInvSqrt S := by
      rw [hWtW]; simp [Matrix.mul_assoc]
    _ = covToCorr S := by
      rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), mul_one, covToCorr]

/-- Squared multiple-correlation identity: for every whitening matrix `W` of a positive-definite
covariance matrix `S` and every variable index `j`, the column sum of squared cross-correlations
`∑ i, (Ψ i j) ^ 2` equals `1`. -/
theorem PosDef.sum_sq_col_whitenCrossCorr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : IsWhiteningMatrix S W) (j : ι) :
    ∑ i, (whitenCrossCorr S W i j) ^ 2 = 1 := by
  have h := congrArg (fun M ↦ M j j) (hS.transpose_whitenCrossCorr_mul_self hW)
  rw [hS.covToCorr_apply_same j] at h
  simpa only [Matrix.mul_apply, transpose_apply, sq] using h

/-! ### Elliptope membership and `[Nontrivial]` definitional witnesses -/

/-- On `Fin d`, the correlation matrix `covToCorr S` of any positive-definite `S` belongs to the
real elliptope `Matrix.elliptope d`. -/
theorem PosDef.covToCorr_mem_elliptope {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    covToCorr S ∈ elliptope d :=
  ⟨hS.posDef_covToCorr.posSemidef, hS.isStandardized_covToCorr⟩

/-- Domain-authentic `[Nontrivial]` positive and negative witnesses for `IsWhiteningMatrix` and
`covToCorr` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
private theorem exists_nontrivial_whiteningMatrix_witnesses :
    ∃ S W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ,
      S.PosDef ∧ W₁ ≠ W₂ ∧ IsWhiteningMatrix S W₁ ∧ IsWhiteningMatrix S W₂ ∧
      ¬ IsWhiteningMatrix S (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧ covToCorr S ∈ elliptope 2 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (2 : ℝ)⁻¹]
  let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -(2 : ℝ)⁻¹]
  have hS : S.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hne : W₁ ≠ W₂ := by
    intro h
    have h1 := congrArg (fun M ↦ M 1 1) h
    norm_num [W₁, W₂] at h1
  have hW₁ : IsWhiteningMatrix S W₁ := by
    rw [IsWhiteningMatrix]
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [S, W₁]); norm_num
  have hW₂ : IsWhiteningMatrix S W₂ := by
    rw [IsWhiteningMatrix]
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [S, W₂]); norm_num
  have hnot : ¬ IsWhiteningMatrix S (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro h
    rw [IsWhiteningMatrix] at h
    have h0 := congrArg (fun M ↦ M 0 0) h
    simp at h0
  exact ⟨S, W₁, W₂, hS, hne, hW₁, hW₂, hnot, hS.covToCorr_mem_elliptope⟩

end Matrix
